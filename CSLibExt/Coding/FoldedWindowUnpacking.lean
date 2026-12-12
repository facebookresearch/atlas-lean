/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedReedSolomon
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Unpacking folded evaluations into overlapping shift tuples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23 and Theorem 5.24, pp. 148–149.
Vadhan lower-bounds agreement during Step 0 of the folded list decoder. The exact endpoint and
loss formulas here address that stage only; constructing the interpolation and list-decoding
algorithm is outside this proof. -/

public section

namespace Cslib.CodingTheory.FoldedWindow

open Finset Polynomial FoldedReedSolomon
variable {F : Type*} [Field F] {N m s : ℕ}

/-- **Scalar site indexed by block and position.**
At block $i$ and offset $j$, use the power with exponent $mi+j$ of the supplied unit $γ$.
The block origin has exponent $mi$ and positions start at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23, p. 148; this is the stated power indexing with zero-based block numbers. -/
@[expose] def site (γ : Fˣ) (i : Fin N) (j : Fin m) : F := (γ : F) ^ (m * i.val + j.val)

private lemma site_eq (γ : Fˣ) (i : Fin N) (j : Fin m) : site γ i j =
    foldedPoints (s := m) γ (fun i : Fin N ↦ γ ^ (m * i.val)) (finProdFinEquiv (i, j)) := by
  simp [site, foldedPoints, pow_add, mul_comm]

/-- **Extract a window's starting site.**
For $1\le s\le m$, each of the $N$ folded blocks has $m-s+1$ allowable starts. If at most
$order(γ)$ scalar positions are used, these starts are distinct, even across different
blocks. The embedding does not include the zero field element.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23 and Step 0 of Theorem 5.24, pp. 148–149;
the book uses a conservative $m-s$ count. This injection retains the last valid start as well. -/
def starts (γ : Fˣ) (hN : N * m ≤ orderOf γ) (hs : 0 < s) (hm : s ≤ m) :
    Fin N × Fin (m - s + 1) ↪ F where
  toFun u := site γ u.1 (⟨u.2.val, by have := u.2.isLt; omega⟩ : Fin m)
  inj' := by
    rintro ⟨i, j⟩ ⟨u, v⟩ H; simp only [site_eq] at H
    have eq := finProdFinEquiv.injective ((foldedPoints_geometric_injective γ hN) H)
    exact Prod.ext (congrArg (fun z : Fin N × Fin m ↦ z.1) eq)
      (Fin.ext (congrArg (fun z : Fin N × Fin m ↦ z.2.val) eq))

/-- **Read a shifted tuple from a folded received word.**
For start $j$ and coordinate $t<s$, read coordinate $j+t$ of the same block. The last start
$j=m-s$ uses the final symbol of the block and does not consult the next block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5), p. 147,
and Theorem 5.24, Step 0, p. 149; this defines the actual within-block received tuple for
arbitrary window width. -/
@[expose] def window (hs : s ≤ m) (r : Fin N → Fin m → F) (u : Fin N × Fin (m - s + 1))
    (t : Fin s) : F := r u.1 ⟨u.2.val + t.val, by have := u.2.isLt; have := t.isLt; omega⟩

/-- **Total unpacking with specified padding.**
Extend the received windows along their injective start map to a word on the entire field.
At unassigned sites consult the supplied padding vector; it is never used to overwrite an
in-block window. No consistency outside the assigned starts is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.24, Step 0, p. 149;
the source requests a full-field received word. The extension and its padding behavior are
specified here. -/
noncomputable def unpack (γ : Fˣ) (hN : N * m ≤ orderOf γ) (hs : 0 < s) (hm : s ≤ m)
    (r : Fin N → Fin m → F) (pad : F → Fin s → F) : F → Fin s → F :=
  Function.extend (starts γ hN hs hm) (window hm r) pad

/-- **Which tuple is stored at each kind of site.**
For positive width, unpacking agrees with every received window on its start. Every other
field point, including zero, receives exactly the chosen padding. These identities hold for
arbitrarily corrupted received blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.24, Step 0, p. 149; these are the precise consistency properties of the extension used here. -/
theorem assignments (γ : Fˣ) (hN : N * m ≤ orderOf γ) (hs : 0 < s) (hm : s ≤ m)
    (r : Fin N → Fin m → F) (pad : F → Fin s → F) : let e := starts γ hN hs hm
    let U := unpack γ hN hs hm r pad
    (∀ u, U (e u) = window hm r u) ∧ (∀ y ∉ Set.range e, U y = pad y) ∧ U 0 = pad 0 := by
  classical
  intro e U; have outside (y : F) (hy : y ∉ Set.range e) : U y = pad y := by
    change Function.extend e (window hm r) pad y = _
    change ¬ ∃ u, e u = y at hy; rw [Function.extend_def, dite_eq_right hy]
  refine ⟨e.injective.extend_apply _ _, outside, outside 0 ?_⟩
  rintro ⟨u, hu⟩; exact (pow_ne_zero _ γ.ne_zero) hu

/-- **Evaluated shift tuple at a field point.**
The $t$-th coordinate is $p(γ^t y)$. All $s$ entries use one base $y$. This definition
includes $y=0$, where all the target coordinates are $p(0)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5), p. 147, and Theorem 5.24, p. 149; this is the shifted evaluation form of the PV target. -/
@[expose] noncomputable def shifted (γ : Fˣ) (s : ℕ) (p : F[X]) (y : F) (t : Fin s) :=
  p.eval ((γ : F) ^ t.val * y)

/-- **Correct entries are consecutive evaluations, not independent blocks.**
At every allowable start, the window in the merged folded encoding agrees coordinatewise
with the shifted target. Consequently the unpacked word agrees there iff the received and
encoded blocks coincide at all $s$ positions of that particular window.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5), p. 147
and Construction 5.23, p. 148; this proves the exact window test from the merged folded encoder.
-/
theorem window_test (γ : Fˣ) (hN : N * m ≤ orderOf γ) (hs : 0 < s) (hm : s ≤ m) (p : F[X])
    (r : Fin N → Fin m → F) (pad : F → Fin s → F) (u : Fin N × Fin (m - s + 1)) :
    let enc := foldedEncode (s := m) γ (fun i : Fin N ↦ γ ^ (m * i.val)) p
    let y := starts γ hN hs hm u
    window hm enc u = shifted γ s p y ∧
    (unpack γ hN hs hm r pad y = shifted γ s p y ↔ window hm r u = window hm enc u) := by
  intro enc y; have eq : window hm enc u = shifted γ s p y := by
    funext t; simp only [window, enc, foldedEncode_apply, shifted, y, starts, site, Units.val_mul,
      Units.val_pow_eq_pow_val, Function.Embedding.coeFn_mk]
    congr 1; simp only [← pow_add]; congr 1; omega
  exact ⟨eq, by rw [(assignments γ hN hs hm r pad).1, eq]⟩

/-- **Exact accounting of omitted sites for a primitive multiplier.**
Put $q=|F|$, take $N=\lfloor(q-1)/m\rfloor$ and assume $\operatorname{ord}(γ)=q-1$.
The field complement of the start sites has $1+((q-1)\bmod m)+N(s-1)$ elements:
zero, the unused tail powers, and the last $s-1$ positions of every full block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23, p. 148
and Theorem 5.24, Step 0, p. 149; the floor blocklength is given there, and the exact deficit is
derived here. -/
theorem omitted [Fintype F] [DecidableEq F] (γ : Fˣ) (hp : orderOf γ = Fintype.card F - 1)
    (hs : 0 < s) (hm : s ≤ m) : let q := Fintype.card F; let N := (q - 1) / m
    let e := starts γ (N := N) (m := m) (hp ▸ Nat.div_mul_le_self _ _) hs hm
    (univ.image e).card = N * (m - s + 1) ∧
      (univ.image e)ᶜ.card = 1 + (q - 1) % m + N * (s - 1) := by
  intro q N e; rw [card_compl, card_image_of_injective _ e.injective, card_univ, Fintype.card_prod]
  simp only [Fintype.card_fin]; refine ⟨trivial, ?_⟩
  have H := Nat.mod_add_div (q - 1) m; change (q - 1) % m + m * N = q - 1 at H
  have hh : m = (m - s + 1) + (s - 1) := by omega
  have P : m * N = N * (m - s + 1) + N * (s - 1) := by
    calc m * N = ((m - s + 1) + (s - 1)) * N := congrArg (·*N) hh
         _ = _ := by ring
  have hq : 0 < q := Fintype.card_pos; change q - _ = _; omega

/-- **Classifying a nonzero site's exponent.**
In a finite field with $q$ elements, take a canonical exponent $a<q-1$ of a primitive unit. Its
site is assigned a received window precisely when $a$ precedes the discarded tail and its residue
modulo $m$ is at most $m-s$. Thus the unassigned tail powers and the omitted within-block starts
are identified by index, not just by their counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23, p. 148
and Theorem 5.24, Step 0, p. 149; this is the complete index test for the within-block unpacking
defined here. -/
theorem assigned_iff [Fintype F] (γ : Fˣ) (hp : orderOf γ = Fintype.card F - 1)
    (hs : 0 < s) (hm : s ≤ m) (a : ℕ) (ha : a < Fintype.card F - 1) :
    let N := (Fintype.card F - 1) / m
    let e := starts γ (N := N) (m := m) (hp ▸ Nat.div_mul_le_self _ _) hs hm
    (γ : F) ^ a ∈ Set.range e ↔ a < N * m ∧ a % m ≤ m - s := by
  intro N e; have hm0 : 0 < m := hs.trans_le hm
  constructor
  · rintro ⟨⟨i, j⟩, h⟩; have hj : j.val < m := by have := j.isLt; omega
    have H : m * i.val + j.val < N * m := calc
      _ < m * i.val + m := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m i.isLt
    have eq : m * i.val + j.val = a := pow_injOn_Iio_orderOf (x := γ)
      (H.trans_le (hp ▸ Nat.div_mul_le_self _ _)) (hp ▸ ha) (Units.ext h)
    rw [← eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]; exact ⟨H, by have := j.isLt; omega⟩
  · rintro ⟨hi, hj⟩; refine ⟨(⟨a / m, (Nat.div_lt_iff_lt_mul hm0).mpr hi⟩, ⟨a % m, by omega⟩), ?_⟩
    change (γ : F) ^ (m * (a / m) + a % m) = _; rw [Nat.add_comm, Nat.mod_add_div]

omit [Field F] in
/-- **Exact damage pattern inside one block.**
A start fails precisely if its interval contains a mismatched scalar position. Thus the
bad starts are the union of the intervals contributed by individual errors; overlapping
intervals are counted only once. The formula applies also to partially matching blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.24, Step 0, p. 149;
the text counts whole correct blocks, whereas this within-block error profile is derived here. -/
theorem damage [DecidableEq F] (hm : s ≤ m) (r c : Fin N → Fin m → F) (i : Fin N) :
    (univ.filter fun j ↦ window hm r (i, j) ≠ window hm c (i, j)) =
      (univ.filter fun a ↦ r i a ≠ c i a).biUnion fun a ↦
        univ.filter fun j : Fin (m - s + 1) ↦ j.val ≤ a.val ∧ a.val < j.val + s := by
  ext j; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Function.ne_iff]
  constructor
  · rintro ⟨t, ht⟩; refine ⟨⟨j.val + t.val, by have := j.isLt; have := t.isLt; omega⟩, ht, by simp⟩
  · rintro ⟨a, h, lo, hi⟩; let t : Fin s := ⟨a.val - j.val, by omega⟩
    refine ⟨t, ?_⟩
    have E : (⟨j.val + t.val, by have := j.isLt; have := t.isLt; omega⟩ : Fin m) = a :=
      Fin.ext (by dsimp [t]; omega)
    change r i _ ≠ c i _; simpa only [E] using h

omit [Field F] in
/-- **Number of starts spoiled by one mismatch.**
If the only erroneous position in a block is $a$, the bad starts are exactly the integers
from $\max(0,a+1-s)$ to $\min(a,m-s)$ inclusive. A boundary error need not destroy as
many windows as an interior one. This also gives the cardinality of each interval in the
union for a general error pattern.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5) and Theorem 5.24, Step 0, pp. 147–149;
this sharp finite single-mismatch count is computed here. -/
theorem single_damage [DecidableEq F] (hm : s ≤ m) (r c : Fin N → Fin m → F) (i : Fin N)
    (a : Fin m) (ha : (univ.filter fun b ↦ r i b ≠ c i b) = {a}) :
    (univ.filter fun j ↦ window hm r (i, j) ≠ window hm c (i, j)).card =
      min (a.val + 1) (m - s + 1) - (a.val + 1 - s) := by
  rw [damage, ha]; simp only [singleton_biUnion]
  rw [← Nat.card_Ico (a.val + 1 - s) (min (a.val + 1) (m - s + 1))]; apply card_nbij Fin.val
  · intro j hj; have H := (mem_filter.mp hj).2; have := j.isLt; simp only [mem_coe, mem_Ico]; omega
  · exact Fin.val_injective.injOn
  · intro b hb; obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩

variable [Fintype F] [DecidableEq F]

/-- **Every good folded block gives all its internal windows.**
If $G$ whole received blocks match the polynomial, there are at least $G(m-s+1)$ matching
sites in the full field, including the final start in every such block. Partially correct
blocks and padding can only increase the agreement count. No independence is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.24, Step 0, p. 149;
the source credits $m-s$ windows per good block. This sharpened count includes the endpoint at
offset $m-s$. -/
theorem transfer (γ : Fˣ) (hN : N * m ≤ orderOf γ) (hs : 0 < s) (hm : s ≤ m) (p : F[X])
    (r : Fin N → Fin m → F) (pad : F → Fin s → F) :
    let enc := foldedEncode (s := m) γ (fun i : Fin N ↦ γ ^ (m * i.val)) p
    let U := unpack γ hN hs hm r pad
    (univ.filter fun i ↦ r i = enc i).card * (m - s + 1) ≤
      (univ.filter fun y ↦ U y = shifted γ s p y).card := by
  intro enc U; let G := univ.filter (fun i ↦ r i = enc i)
  let T := G ×ˢ (univ : Finset (Fin (m - s + 1))); let e := starts γ hN hs hm
  have H : T.image e ⊆ univ.filter (fun y ↦ U y = shifted γ s p y) := by
    intro y hy; obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    have hg := (mem_filter.mp (mem_product.mp hu).1).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply (window_test γ hN hs hm p r pad u).2.mpr
    funext j; exact congrFun hg _
  simpa only [card_image_of_injective _ e.injective, T, card_product, card_univ, Fintype.card_fin]
    using card_le_card H

/-- **Agreement threshold after floor rounding and boundary loss.**
For a finite field with $q$ elements, a primitive multiplier and $N=\lfloor(q-1)/m\rfloor$,
define $D=1+((q-1)\bmod m)+N(s-1)$ and $K=m-s+1$. With $G$ good blocks and $A$ matching
full-field tuples, $q-A\le D+(N-G)K$. Strict folded agreement $G>εN$ thus gives $A>ε(q-D)$, even
at $s=m$ where the conservative $m-s$ count is zero. No division by a possibly zero number of
folded blocks is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Theorem 5.24, Step 0, p. 149;
the source estimates the loss asymptotically at its chosen redundancy. Here an exact finite
deficit and strict implication are proved for any legal width. -/
theorem loss (γ : Fˣ) (hp : orderOf γ = Fintype.card F - 1) (hs : 0 < s) (hm : s ≤ m) (p : F[X]) :
    let q := Fintype.card F; let N := (q - 1) / m; let K := m - s + 1
    ∀ (r : Fin N → Fin m → F) (pad : F → Fin s → F),
    let U := unpack γ (hp ▸ Nat.div_mul_le_self _ _) hs hm r pad
    let A := (univ.filter fun y ↦ U y = shifted γ s p y).card
    let G := (univ.filter fun i ↦ r i = foldedEncode γ (fun i : Fin N ↦ γ ^ (m * i.val)) p i).card
    let D := 1 + (q - 1) % m + N * (s - 1)
    q - A ≤ D + (N - G) * K ∧ ∀ ε : ℝ, ε * N < G → ε * (q - D : ℕ) < A := by
  intro q N K r pad U A G D
  have H : G * K ≤ A := transfer γ _ hs hm p r pad
  obtain ⟨h1, h2⟩ := omitted γ hp hs hm
  rw [card_compl, h1] at h2; change q - N * K = D at h2
  have hused : N * K ≤ q := h1 ▸ card_le_univ _
  have hg : G ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  constructor
  · rw [Nat.sub_mul]; have := Nat.mul_le_mul_right K hg; omega
  · intro ε he; rw [show q - D = N * K by omega, Nat.cast_mul,← mul_assoc]
    exact (mul_lt_mul_of_pos_right he (by dsimp [K]; positivity)).trans_le (by exact_mod_cast H)

omit [DecidableEq F] in
/-- **Iterated field Frobenius acts as a shift modulo the binomial.**
In a finite field with $q$ elements, let $E=X^{q-1}-γ$ and keep any polynomial $p$ and $j\ge0$.
In the quotient by $E$, the power $p^{q^j}$ equals $p(γ^j X)$. This calculation uses finite-field
coefficients but neither irreducibility of $E$ nor primitivity of the nonzero multiplier.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, discussion preceding Eq. (5.5), p. 147,
and Step 0, p. 149; the congruence used to identify the shifted PV symbols is proved here in the
polynomial quotient. -/
theorem frobenius_shift (γ : Fˣ) (p : F[X]) (j : ℕ) : let q := Fintype.card F
    let E := X ^ (q - 1) - C (γ : F)
    AdjoinRoot.mk E (p ^ (q ^ j)) = AdjoinRoot.mk E (p.comp (C ((γ : F) ^ j) * X)) := by
  intro q E; let x := AdjoinRoot.root E
  have hx : x ^ (q - 1) = AdjoinRoot.of E (γ : F) := by
    apply sub_eq_zero.mp
    simpa only [E, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, x] using
      (AdjoinRoot.mk_self (f := E))
  have hq : 1 ≤ q := Fintype.card_pos
  have hxq : x ^ q = (AdjoinRoot.of E (γ : F)) * x := by
    calc x ^ q = x ^ (q - 1 + 1) := congrArg (x^·) (Nat.sub_add_cancel hq).symm
         _ = _ := by rw [pow_succ, hx]
  have step (f : F[X]) : AdjoinRoot.mk E (f ^ q) = AdjoinRoot.mk E (f.comp (C (γ : F) * X)) := by
    rw [← FiniteField.Polynomial.expand_card, expand_eq_comp_X_pow, ← AdjoinRoot.aeval_eq,
      ← AdjoinRoot.aeval_eq, aeval_comp, aeval_comp, map_pow, aeval_X, map_mul, aeval_C, aeval_X]
    exact congrArg (fun z ↦ (aeval z) f) hxq
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ q, pow_mul, map_pow, ih, ← map_pow, step, comp_assoc, mul_comp, C_comp, X_comp]
    simp only [pow_succ, map_mul]; ring_nf

omit [DecidableEq F] in
/-- **Canonical remainder and the field-evaluation tuple.**
In a finite field with $q$ elements, when $\deg p<q-1$ (the natural-degree bound also includes
zero), no further degree reduction of the shift is needed. Evaluating the remainder of $p^{q^j}$
at any $y$ gives $p(γ^j y)$, so each entry in the shift tuple really is a PV remainder
evaluation. Without this degree condition the congruence alone does not assert equality of field
evaluations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5), p. 147;
this finite remainder statement makes the no-further-reduction degree hypothesis explicit. -/
theorem remainder_shift (γ : Fˣ) (p : F[X]) (j : ℕ) (hd : p.natDegree < Fintype.card F - 1) :
    let q := Fintype.card F; let E := X ^ (q - 1) - C (γ : F)
    (p ^ (q ^ j)) %ₘ E = p.comp (C ((γ : F) ^ j) * X) ∧
      ∀ y, ((p ^ (q ^ j)) %ₘ E).eval y = p.eval ((γ : F) ^ j * y) := by
  intro q E
  have mono : E.Monic := monic_X_pow_sub_C _ (by dsimp [q]; omega)
  have aux := Nat.mul_le_mul_left p.natDegree (natDegree_C_mul_le ((γ : F) ^ j) X)
  have hc : (p.comp (C ((γ : F) ^ j) * X)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans (by simpa only [natDegree_X, mul_one] using aux)
  have eq := modByMonic_eq_of_dvd_sub mono (AdjoinRoot.mk_eq_mk.mp (frobenius_shift γ p j))
  rw [(modByMonic_eq_self_iff mono).mpr (degree_lt_degree (hc.trans_lt (by
    dsimp only [E, q]; rwa [natDegree_X_pow_sub_C])))] at eq
  exact ⟨eq, fun y ↦ by rw [eq, eval_comp]; simp⟩

/-- **Agreement with the iterated-remainder PV target.**
Let $q=|F|$, $N=\lfloor(q-1)/m\rfloor$, and let $γ$ generate the units. For a polynomial
of natural degree below $q-1$, unpacking gives at least $G(m-s+1)$ matches to the actual
remainder tuples evaluated on the field, where $G$ counts fully matching received blocks.
Only the unpacking and the target identification are asserted, not list recovery.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Eq. (5.5), p. 147,
and Theorem 5.24, Step 0, p. 149; this combines its algebraic interpretation with the inclusive
window count proved here. -/
theorem pv_transfer (γ : Fˣ) (hp : orderOf γ = Fintype.card F - 1) (hs : 0 < s) (hm : s ≤ m)
    (p : F[X]) (hd : p.natDegree < Fintype.card F - 1) : let q := Fintype.card F
    let N := (q - 1) / m; let E := X ^ (q - 1) - C (γ : F)
    ∀ (r : Fin N → Fin m → F) (pad : F → Fin s → F),
    let U := unpack γ (hp ▸ Nat.div_mul_le_self _ _) hs hm r pad
    let enc := foldedEncode γ (fun i : Fin N ↦ γ ^ (m * i.val)) p
    (univ.filter fun i ↦ r i = enc i).card * (m - s + 1) ≤
      (univ.filter fun y ↦ U y = fun t : Fin s ↦ ((p ^ (q ^ t.val)) %ₘ E).eval y).card := by
  intro q N E r pad U enc
  have eq (y : F) : (fun t : Fin s ↦ ((p ^ (q ^ t.val)) %ₘ E).eval y) = shifted γ s p y :=
    funext fun t ↦ (remainder_shift γ p t.val hd).2 y
  simp_rw [eq]; exact transfer γ (hp ▸ Nat.div_mul_le_self _ _) hs hm p r pad

end Cslib.CodingTheory.FoldedWindow
