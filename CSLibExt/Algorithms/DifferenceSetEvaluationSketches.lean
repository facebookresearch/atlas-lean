/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-!
# Exact set reconciliation from monic evaluation sketches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan records
the polynomial root bound and describes full-field Reed–Solomon evaluation. The set-difference
sketches, uniqueness for directed differences and their sampling conditions are local results.
-/

@[expose] public section
open Finset Polynomial
open scoped Polynomial

namespace DifferenceSetEvaluationSketches

variable {F : Type*} [Field F]

/-- **One evaluation symbol.** For a finite set of distinct field keys `S`, send the product
of `t-a` over its keys at the agreed site `t`. The empty product is one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, pp. 139–140, uses polynomial evaluations. This choice of a set's
characteristic polynomial as message is local. -/
def symbol (S : Finset F) (t : F) : F := ∏ a ∈ S, (t - a)

private noncomputable def poly (S : Finset F) : F[X] := ∏ a ∈ S, (X - C a)

private theorem eval_poly (S : Finset F) (t : F) : (poly S).eval t = symbol S t := by
  simp [poly, symbol, eval_prod]

private theorem monic (S : Finset F) : (poly S).Monic := monic_prod_X_sub_C id S

private theorem deg (S : Finset F) : (poly S).natDegree = S.card := by
  rw [poly, natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]; simp

private theorem zero_iff (S : Finset F) (t : F) : symbol S t = 0 ↔ t ∈ S := by
  simp [symbol, prod_eq_zero_iff, sub_eq_zero]

variable [DecidableEq F]

private theorem factor (A B : Finset F) (t : F) :
    symbol A t = symbol (A \ B) t * symbol (A ∩ B) t := by
  simpa only [symbol, sdiff_union_inter] using
    (prod_union (f := fun a => t - a) (disjoint_sdiff_inter A B))

/-- **Intersection cancellation.**
Over a field $F$, at every site outside `B`, both denominators are nonzero, and the quotient of
two set summaries is the quotient for the directed differences alone. A numerator-only key is a
legal evaluation site and can give ratio zero. A common key is not a legal raw denominator site
even if the reduced quotient has no pole there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, pp. 139–140, treats polynomial evaluations. Cancellation of shared keys and the denominator
condition are part of the reconciliation argument here. -/
theorem cancel (A B : Finset F) {t : F} (ht : t ∉ B) :
    symbol A t / symbol B t = symbol (A \ B) t / symbol (B \ A) t := by
  have h₁ : symbol B t ≠ 0 := mt (zero_iff ..).1 ht
  have h₂ : symbol (B \ A) t ≠ 0 := mt (zero_iff ..).1 fun h => ht (mem_sdiff.mp h).1
  apply (div_eq_div_iff h₁ h₂).2
  rw [factor A B, factor B A, inter_comm B A]; ring

omit [DecidableEq F] in
private theorem agree {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic) (same : P.natDegree = Q.natDegree)
    (T : Finset F) (size : P.natDegree ≤ T.card) (val : ∀ t ∈ T, P.eval t = Q.eval t) : P = Q := by
  by_contra h
  have hn := sub_ne_zero.mpr h
  have hd := degree_sub_lt_left (by
    rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, same])
    hP.ne_zero (hP.trans hQ.symm)
  have roots : T.card ≤ (P - Q).natDegree := card_le_degree_of_subset_roots fun x hx =>
    (mem_roots hn).2 (by simpa [IsRoot, eval_sub] using sub_eq_zero.mpr (val x hx))
  rw [degree_eq_natDegree hn, degree_eq_natDegree hP.ne_zero, Nat.cast_lt] at hd
  omega

omit [DecidableEq F] in
private theorem distinguish (X Y U V : Finset F) (h : Disjoint X Y) (g : Disjoint U V)
    (eq : poly X * poly V = poly U * poly Y) : X = U ∧ Y = V := by
  classical
  have atKey (a : F) := congrArg (Polynomial.eval a) eq
  have cover (a : F) : (a ∈ X ∨ a ∈ V) ↔ (a ∈ U ∨ a ∈ Y) := by
    have e := atKey a
    simp only [eval_mul, eval_poly] at e
    simpa only [mul_eq_zero, zero_iff] using (congrArg (· = 0) e).to_iff
  constructor <;> ext a <;> specialize cover a <;>
    have h₁ : a ∈ X → a ∉ Y := fun ha => disjoint_left.mp h ha <;>
    have h₂ : a ∈ U → a ∉ V := fun ha => disjoint_left.mp g ha <;> tauto

omit [DecidableEq F] in
/-- **Sharp uniqueness from bounded directed differences.** Compare disjoint candidates `(X,Y)`
and `(U,V)` over a field, each of total size at most `d`, with the same signed cardinality
imbalance. If their ratios agree at `d` or more distinct sites outside both denominators,
then the two numerator sets and the two denominator sets coincide. Equal imbalance makes the
cross-products have equal degree at most `d`; monicity cancels their leading terms before the
root bound is applied. This also covers `d=0`, with no evaluation sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §5.1, Proposition 5.15, p. 140, uses the root bound for ordinary
polynomial agreement. The directed-set conclusion is local. -/
theorem uniqueness (T X Y U V : Finset F) (d : ℕ) (h : Disjoint X Y) (g : Disjoint U V)
    (small : X.card + Y.card ≤ d) (small' : U.card + V.card ≤ d)
    (balance : (X.card : ℤ) - Y.card = (U.card : ℤ) - V.card) (sites : d ≤ T.card)
    (away : Disjoint T Y) (away' : Disjoint T V)
    (eq : ∀ t ∈ T, symbol X t / symbol Y t = symbol U t / symbol V t) : X = U ∧ Y = V := by
  classical
  apply distinguish X Y U V h g
  apply agree ((monic X).mul (monic V)) ((monic U).mul (monic Y)) _ T
  · rw [natDegree_mul (monic X).ne_zero (monic V).ne_zero, deg, deg]; omega
  · intro t ht
    simp only [eval_mul, eval_poly]
    exact (div_eq_div_iff (mt (zero_iff Y t).1 (disjoint_left.mp away ht))
      (mt (zero_iff V t).1 (disjoint_left.mp away' ht))).1 (eq t ht)
  · simp only [natDegree_mul (monic X).ne_zero (monic V).ne_zero,
      natDegree_mul (monic U).ne_zero (monic Y).ne_zero, deg]; omega

/-- **Candidate consistent with a sketch.** A disjoint numerator/denominator pair must satisfy
the total-size budget `d`, signed size difference `s`, nonvanishing denominators on `T`, and
every supplied ratio `r t`. Distinctness of sites is encoded by `Finset`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, pp. 139–140. This finite consistency test for reconciliation is defined here, not a
Reed–Solomon decoding algorithm from the source. -/
def fits (T : Finset F) (r : F → F) (d : ℕ) (s : ℤ) (xy : Finset F × Finset F) : Bool :=
  decide (Disjoint xy.1 xy.2 ∧ xy.1.card + xy.2.card ≤ d ∧
    (xy.1.card : ℤ) - xy.2.card = s ∧ Disjoint T xy.2 ∧
    ∀ t ∈ T, symbol xy.1 t / symbol xy.2 t = r t)

private def sets (keys : List F) : List (Finset F) := keys.sublists.map List.toFinset

omit [Field F] in
private theorem listed (keys : List F) (X : Finset F) : X ∈ sets keys ↔ X ⊆ keys.toFinset := by
  constructor
  · intro h; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h; intro a ha
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp ha))
  · intro h; refine List.mem_map.mpr ⟨keys.filter (fun a => decide (a ∈ X)),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext a; simp only [List.toFinset_filter, decide_eq_true_eq, mem_filter, List.mem_toFinset,
      and_iff_right_iff_imp]; exact fun ha => List.mem_toFinset.mp (h ha)

/-- **Bounded finite reconstruction.** Enumerate all subsets of the supplied key list for
each directed difference, returning the first disjoint pair consistent with the sketch or
`none` if there is no match. This is exhaustive search over candidates, not an efficient
rational interpolation claim. The key universe may be a proper subset of an infinite field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, pp. 139–140, uses finite-field evaluation. The reconciliation search, its finite key list
and its exactness guarantee are local. -/
def decode (keys : List F) (T : Finset F) (r : F → F) (d : ℕ) (s : ℤ) :
    Option (Finset F × Finset F) :=
  let L := keys.sublists.map List.toFinset
  (L ×ˢ L).find? (fits T r d s)

/-- **Exact recovery from the original summaries.**
For two finite sets `A,B` of keys in a field $F$, supply their raw symbol quotients on `T` and
the signed difference of their sizes. The finite key list only needs to cover the two
differences, not the common keys. With total difference size at most `d`, at least `d` distinct
sites and no denominator key in `T`, search returns exactly the ordered pair `(A∖B,B∖A)`,
including when both differences are empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, and §5.1, pp. 139–140, supply ordinary polynomial facts. Cancellation,
monic uniqueness and reconstruction together are proved here. -/
theorem recover (A B T : Finset F) (keys : List F) (d : ℕ) (sites : d ≤ T.card)
    (away : Disjoint T B) (bound : (A \ B).card + (B \ A).card ≤ d)
    (hx : A \ B ⊆ keys.toFinset) (hy : B \ A ⊆ keys.toFinset) :
    decode keys T (fun t => symbol A t / symbol B t) d ((A.card : ℤ) - B.card) =
      some (A \ B, B \ A) := by
  let X := A \ B; let Y := B \ A
  have dis : Disjoint X Y :=
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have bal : (X.card : ℤ) - Y.card = (A.card : ℤ) - B.card := by
    have h₁ := card_sdiff_add_card_inter A B; have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂; dsimp [X,Y]; omega
  have off : Disjoint T Y := away.mono_right sdiff_subset
  let r t := symbol A t / symbol B t
  let p := fits T r d ((A.card : ℤ) - B.card)
  have ok : p (X,Y) = true := decide_eq_true ⟨dis, bound, bal, off, fun t ht =>
    (cancel A B (disjoint_left.mp away ht)).symm⟩
  let L := sets keys
  have mem : (X,Y) ∈ L ×ˢ L := List.mem_product.mpr ⟨(listed ..).2 hx, (listed ..).2 hy⟩
  change (L ×ˢ L).find? p = some (X,Y)
  cases e : (L ×ˢ L).find? p with
  | none => exact False.elim ((List.find?_eq_none.mp e _ mem) ok)
  | some z =>
    obtain ⟨u,v⟩ := z
    obtain ⟨hd,hs,hb,ho,he⟩ := of_decide_eq_true (List.find?_some (p := p) e)
    obtain ⟨rfl,rfl⟩ := uniqueness T u v X Y d hd dis hs bound (hb.trans bal.symm) sites ho off
      (fun t ht => (he t ht).trans (cancel A B (disjoint_left.mp away ht)))
    rfl

/-- **Recovery of the sender's whole set.** A receiver knowing `B` computes its own denominator
symbols. Given a sender's evaluations `send`, the sender's cardinality `size`, the error budget
`d` and a finite candidate-key list, reconstruct the directed changes, delete stale keys and add
new keys. Only values of `send` on `T` are read in the consistency test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, pp. 139–140, represents a codeword by evaluations. Applying evaluations to transmit set
changes is the construction here. -/
def reconcile (B T : Finset F) (keys : List F) (send : F → F) (size d : ℕ) : Option (Finset F) :=
  (decode keys T (fun t => send t / symbol B t) d ((size : ℤ) - B.card)).map
    fun xy => (B \ xy.2) ∪ xy.1

/-- **Exact reconciliation with receiver side information.**
Over a field $F$, if the supplied cardinality and symbols on `T` come from `A`, `T` has at least
`d` elements and is disjoint from `B`, and the two differences have at most `d` keys in total, the
receiver reconstructs exactly `A`. Its finite candidate universe need only contain the
differences; all common keys remain in its local set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, p. 14 and §5.1, pp. 139–140. This receiver-side reconstruction and its side conditions are
local consequences of the polynomial root bound. -/
theorem reconcile_spec (A B T : Finset F) (keys : List F) (d : ℕ) (sd : d ≤ T.card)
    (away : Disjoint T B) (h : (A \ B).card + (B \ A).card ≤ d)
    (hx : A \ B ⊆ keys.toFinset) (hy : B \ A ⊆ keys.toFinset) (send : F → F)
    (hs : ∀ t ∈ T, send t = symbol A t) : reconcile B T keys send A.card d = some A := by
  have same : fits T (fun t => send t / symbol B t) d ((A.card : ℤ) - B.card) =
      fits T (fun t => symbol A t / symbol B t) d ((A.card : ℤ) - B.card) := by
    funext xy; simp only [fits]; congr 1; apply propext; constructor <;>
      rintro ⟨hd,hb,he,ht,hr⟩ <;> refine ⟨hd,hb,he,ht,fun t hT => ?_⟩ <;>
      simpa [hs t hT] using hr t hT
  have hd := recover A B T keys d sd away h hx hy
  unfold reconcile decode; rw [same]; unfold decode at hd; rw [hd]; apply congrArg some
  ext x; simp; tauto

/-- **Agreement with corrupted ratios.** For two disjoint reduced candidates over a field,
assume the same signed size imbalance, total sizes at most `d`, and no pole on `T`. If the
two candidates each disagree with a supplied function at at most `e` sites of `T`, then
`d+2e` distinct sites suffice for the candidates to coincide. This is a uniqueness certificate,
not a fast error-correcting algorithm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.15, p. 140, uses agreement for polynomial codes. The `d+2e` threshold here is
for the pairs of reduced set summaries with known imbalance. -/
theorem noisy_unique (T X Y U V : Finset F) (d e : ℕ) (r : F → F)
    (h : Disjoint X Y) (g : Disjoint U V) (small : X.card + Y.card ≤ d)
    (small' : U.card + V.card ≤ d) (bal : (X.card : ℤ) - Y.card = (U.card : ℤ) - V.card)
    (sites : d + 2 * e ≤ T.card) (off : Disjoint T Y) (off' : Disjoint T V)
    (err : #{t ∈ T | symbol X t / symbol Y t ≠ r t} ≤ e)
    (err' : #{t ∈ T | symbol U t / symbol V t ≠ r t} ≤ e) : X = U ∧ Y = V := by
  let B := T.filter fun t => symbol X t / symbol Y t ≠ r t
  let C := T.filter fun t => symbol U t / symbol V t ≠ r t
  let S := T \ (B ∪ C)
  have room : d ≤ S.card := by
    have hu := card_union_le B C; have hs := card_le_card_sdiff_add_card (s := T) (t := B ∪ C)
    change B.card ≤ e at err; change C.card ≤ e at err'; dsimp [S]; omega
  apply uniqueness S X Y U V d h g small small' bal room (off.mono_left sdiff_subset)
    (off'.mono_left sdiff_subset)
  intro t ht; obtain ⟨hT,hbad⟩ := mem_sdiff.mp ht
  simp only [B, C, mem_union, mem_filter, hT, true_and, not_or, not_not] at hbad
  exact hbad.1.trans hbad.2.symm

/-- **General site-count obstruction when numerator-only sites are allowed.**
Let `T` be any finite set of sites in a field $F$ and take two distinct extra keys `a,b` outside
it. With budget `|T|+1`, the two candidates `(T∪{a},∅)` and `(T∪{b},∅)` are distinct but have the
same imbalance and pass exactly the same all-zero sketch on `T`. Thus one fewer site cannot
suffice in general.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, supplies the root bound. This sharpness family for set sketches is given
here; its denominators are all identically one. -/
theorem one_short (T : Finset F) {a b : F} (ha : a ∉ T) (hb : b ∉ T) (hne : a ≠ b) :
    let P : Finset F × Finset F := (insert a T, ∅)
    let Q : Finset F × Finset F := (insert b T, ∅)
    P ≠ Q ∧ fits T (fun _ => 0) (T.card + 1) ((T.card : ℤ) + 1) P = true ∧
      fits T (fun _ => 0) (T.card + 1) ((T.card : ℤ) + 1) Q = true := by
  have yes (x : F) (hx : x ∉ T) : fits T (fun _ => 0) (T.card + 1) ((T.card : ℤ) + 1)
      (insert x T, ∅) = true := by
    have hz (t : F) (ht : t ∈ T) : symbol (insert x T) t = 0 :=
      (zero_iff _ _).2 (mem_insert_of_mem ht)
    apply decide_eq_true
    refine ⟨by simp, by simp [hx], by simp [hx], by simp, ?_⟩
    intro t ht; rw [hz t ht, zero_div]
  refine ⟨fun eq => ?_, yes a ha, yes b hb⟩
  have hh := congrArg (fun xy : Finset F × Finset F => a ∈ xy.1) eq
  simp [ha, hne] at hh

end DifferenceSetEvaluationSketches
