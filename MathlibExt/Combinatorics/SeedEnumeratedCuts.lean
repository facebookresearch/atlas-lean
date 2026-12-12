/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Finding a heavy cut by enumerating polynomial labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.1, Algorithm 3.20, p. 63;
§3.6, Problem 3.4(2), p. 75. The exercise asks for a near-half cut with near-linear time and
logarithmic space. The finite seed, cut and operation-count guarantees are proved for the
represented model; these are not a general machine-time or workspace theorem. -/

public section

namespace Combinatorics.SeedCut

open Polynomial Finset
variable {F : Type*} [Field F] {N : ℕ}
private abbrev width (N : ℕ) := Nat.clog 2 N
private abbrev bit (v : Fin N) (i : Fin (width N)) := v.val.testBit i.val
private abbrev Edge (N : ℕ) := Fin N × Fin N × ℕ

/-- **Evaluate a binary coefficient string.**
The $k$ binary coefficients are stored in little-endian order. For $k>0$ the field polynomial
evaluated by the recursion has degree below $k$. The empty string evaluates to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), p. 75;
the hint suggests polynomial evaluation. This recursion uses binary digits as field coefficients.
-/
@[expose] def horner {R : Type*} [Semiring R] (a : R) : {k : ℕ} → (Fin k → Bool) → R
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + a * horner a (Fin.tail x)

private noncomputable abbrev poly {k : ℕ} (x : Fin k → Bool) : F[X] := horner X x
private lemma val_poly {k : ℕ} (x : Fin k → Bool) (a : F) : (poly x).eval a = horner a x := by
  induction k with
  | zero => simp [poly, horner]
  | succ k ih => simp only [poly, horner, eval_add, eval_mul, eval_X]; rw [← ih]; split_ifs <;> simp

private lemma coeff_poly {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    (poly (F := F) x).coeff i.val = if x i then 1 else 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases h : x 0 <;> simp [poly, horner, h]
    · cases h : x 0 <;> simp only [poly, horner, h, Bool.false_eq_true, ite_false, ite_true,
        zero_add, coeff_add, Fin.val_succ, coeff_one, Nat.add_one_ne_zero, coeff_X_mul] <;>
        exact ih (Fin.tail x) j

private lemma degree_poly {k : ℕ} (x : Fin k → Bool) : (poly (F := F) x).natDegree ≤ k - 1 := by
  induction k with
  | zero => simp [poly, horner]
  | succ k ih =>
    cases k with
    | zero => simp [poly, horner]; split_ifs <;> simp
    | succ k =>
      apply natDegree_add_le_of_degree_le
      · split_ifs <;> simp
      · have h := natDegree_mul_le (p := (X : F[X])) (q := poly (Fin.tail x))
        simp only [natDegree_X] at h; have he := ih (Fin.tail x)
        dsimp only [poly] at h he; omega

private lemma bit_inj : Function.Injective (bit (N := N)) := by
  intro v w h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < width N
  · exact congrFun h ⟨i, hi⟩
  · have hn := (Nat.le_pow_clog (by decide : 1 < 2) N).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (v.isLt.trans_le hn), Nat.testBit_lt_two_pow (w.isLt.trans_le hn)]

/-- **One vertex's side of the cut.**
Write the vertex index in $\lceil\log_2 N\rceil$ bits. The seed $(a,b)$ assigns it the bit
$\ell(bP_v(a))$ using a supplied additive functional to the binary field. Reading that bit
for any vertex decodes the cut; no table of all vertex labels is part of the output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1)–(2), p. 75;
the hint composes evaluation with a hash. Here the second map needs only unbiased differences for
cuts. -/
@[expose] def side (ℓ : F →+ ZMod 2) (s : F × F) (v : Fin N) :=
  ℓ (s.2 * horner s.1 (fun i : Fin (Nat.clog 2 N) ↦ v.val.testBit i))

private def collisions [Fintype F] [DecidableEq F] (v w : Fin N) :=
  (univ.filter (fun a : F ↦ horner a (bit v) = horner a (bit w))).card
private lemma collision_bound [Fintype F] [DecidableEq F] {v w : Fin N} (h : v ≠ w) :
    collisions (F := F) v w ≤ width N - 1 := by
  let T := univ.filter (fun a : F ↦ horner a (bit v) = horner a (bit w))
  by_contra! H
  have eq := eq_of_natDegree_lt_card_of_eval_eq' (poly (bit v)) (poly (bit w)) T
    (fun a ha ↦ by simpa only [val_poly] using (mem_filter.mp ha).2)
    (lt_of_le_of_lt (max_le (degree_poly _) (degree_poly _)) H)
  apply h; apply bit_inj; funext i
  have e := congrArg (fun p : F[X] ↦ p.coeff i.val) eq
  rw [coeff_poly, coeff_poly] at e; cases a : bit v i <;> cases b : bit w i <;> simp_all

private lemma half [Fintype F] (ℓ : F →+ ZMod 2) (hz : ∃ z, ℓ z = 1) (d : F) (hd : d ≠ 0) :
    2 * (univ.filter fun b ↦ ℓ (b * d) ≠ 0).card = Fintype.card F := by
  obtain ⟨z, hz⟩ := hz
  have flip (b : F) : ℓ ((b + z / d) * d) = ℓ (b * d) + 1 := by
    rw [add_mul, div_mul_cancel₀ _ hd, map_add, hz]
  have eq : (univ.filter fun b ↦ ℓ (b * d) ≠ 0).card =
      (univ.filter fun b ↦ ¬ ℓ (b * d) ≠ 0).card := by
    refine card_equiv (Equiv.addRight (z / d)) fun b ↦ ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, flip]
    exact (by decide : ∀ c : ZMod 2, c ≠ 0 ↔ ¬ c + 1 ≠ 0) _
  have H := card_filter_add_card_filter_not (s := univ) (fun b ↦ ℓ (b * d) ≠ 0)
  rw [card_univ] at H; omega

/-- **A field multiplier enumerates every binary linear functional.**
On a finite binary extension, fix a linear functional taking the value one. Composing it
with multiplication by $b$ gives a bijection from field elements to the whole binary dual.
Thus a uniformly chosen multiplier is precisely a uniformly chosen linear functional.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1)–(2), p. 75;
the hint uses a second hash after evaluation. The multiplier representation of the binary dual is
proved here; this does not make the two vertex bits jointly uniform. -/
theorem all_masks [Finite F] [Algebra (ZMod 2) F] (ℓ : F →ₗ[ZMod 2] ZMod 2) (hz : ∃ z, ℓ z = 1) :
    Function.Bijective (fun b : F ↦ ℓ.comp (LinearMap.mulLeft (ZMod 2) b)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofInjective (fun f : F →ₗ[ZMod 2] ZMod 2 ↦ (f : F → ZMod 2)) DFunLike.coe_injective
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · intro a b h; by_contra hn; obtain ⟨z, hz⟩ := hz
    let x := z / (a - b)
    have h0 : ℓ (a * x) = ℓ (b * x) := LinearMap.congr_fun h x
    have he : a * x - b * x = z := by rw [← sub_mul]; dsimp [x]; field_simp [sub_ne_zero.mpr hn]
    have H := congrArg ℓ he; rw [map_sub, h0, sub_self, hz] at H; exact zero_ne_one H
  · rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := F →ₗ[ZMod 2] ZMod 2)]
    simp

/-- **Exact count of seeds separating one edge.**
For a $q$-element field and a functional taking value one somewhere, twice the count of
separating seeds is $q(q-c)$, where $c$ counts equal polynomial evaluations of the two
endpoints. At each noncollision exactly half the multipliers separate them. This argument
also counts a loop correctly, though the near-half guarantee requires loopless edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1)–(2), p. 75;
the polynomial-evaluation hint motivates the family. This edge-specific crossing count is proved
here. -/
theorem crossings [Fintype F] [DecidableEq F] (ℓ : F →+ ZMod 2) (hz : ∃ z, ℓ z = 1) (v w : Fin N) :
    2 * (univ.filter fun s ↦ side ℓ s v ≠ side ℓ s w).card = Fintype.card F *
      (Fintype.card F - (univ.filter (fun a : F ↦
        horner a (fun i : Fin (Nat.clog 2 N) ↦ v.val.testBit i) =
        horner a (fun i : Fin (Nat.clog 2 N) ↦ w.val.testBit i))).card) := by
  let f (a : F) := horner a (bit v); let g (a : F) := horner a (bit w)
  have per (a : F) : 2 * (univ.filter fun b ↦ ℓ (b * f a) ≠ ℓ (b * g a)).card =
      if f a = g a then 0 else Fintype.card F := by
    split_ifs with H
    · simp [H]
    · simpa only [mul_sub, map_sub, sub_ne_zero] using half ℓ hz (f a - g a) (sub_ne_zero.mpr H)
  have H := card_filter_add_card_filter_not (s := univ) (fun a ↦ f a = g a)
  rw [card_univ] at H
  rw [card_filter, Fintype.sum_prod_type, mul_sum]
  change (∑ a, 2 * ∑ b, if ℓ (b * f a) ≠ ℓ (b * g a) then 1 else 0) = _
  simp_rw [sum_boole, Nat.cast_id, per]
  rw [show (∑ a, if f a = g a then 0 else Fintype.card F) =
      (univ.filter fun a ↦ ¬ f a = g a).card * Fintype.card F by rw [sum_ite]; simp]
  change _ = Fintype.card F * (Fintype.card F - (univ.filter fun a ↦ f a = g a).card)
  rw [mul_comm]; congr 1; omega

/-- **One scored pass over a weighted edge list.**
Each entry gives its two endpoints and a natural weight. Inspect it once and add the weight
if the endpoint bits differ. Return the cut weight and the number of entries inspected.
Repeated edges add separately; loops score zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.1, Algorithm 3.20, p. 63;
the book compares cut sizes. Here a weighted list scan also records its inspection count. -/
@[expose] def scan (c : Fin N → ZMod 2) : List (Fin N × Fin N × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (v, w, b) :: es => let a := scan c es; ((if c v ≠ c w then b else 0) + a.1, a.2 + 1)

private lemma reads (c : Fin N → ZMod 2) (es : List (Edge N)) : (scan c es).2 = es.length := by
  induction es with | nil => rfl | cons e es ih => simp [scan, ih]

private def search (ℓ : F →+ ZMod 2) (es : List (Edge N)) : List (F × F) → (F × F) × ℕ × ℕ
  | [] => (0, 0, 0)
  | s :: ss =>
    let now := scan (side ℓ s) es
    let prev := search ℓ es ss
    if prev.2.1 ≤ now.1 then (s, now.1, now.2 + prev.2.2)
    else (prev.1, prev.2.1, now.2 + prev.2.2)

private lemma search_spec (ℓ : F →+ ZMod 2) (es : List (Edge N)) (ss : List (F × F)) :
    let r := search ℓ es ss
    (ss ≠ [] → (scan (side ℓ r.1) es).1 = r.2.1) ∧
    (∀ s ∈ ss, (scan (side ℓ s) es).1 ≤ r.2.1) ∧ r.2.2 = ss.length * es.length := by
  induction ss with
  | nil => simp [search]
  | cons s ss ih =>
    obtain ⟨correct, best, cost⟩ := ih
    simp only [search, List.cons_ne_nil, ne_eq, not_false_eq_true, true_implies, List.mem_cons,
      List.length_cons, Nat.add_mul, one_mul, reads]
    split_ifs with h
    · exact ⟨rfl, fun z hz ↦ hz.elim (fun e ↦ e ▸ le_rfl) (fun h' ↦ (best _ h').trans h),
        by dsimp only; rw [cost, Nat.add_comm]⟩
    · have hn : ss ≠ [] := by rintro rfl; simp [search] at h
      exact ⟨correct hn, fun z hz ↦ hz.elim (fun e ↦ e ▸ (le_of_not_ge h)) (best z),
        by dsimp only; rw [cost, Nat.add_comm]⟩

/-- **Best enumerated cut and its exact charges.**
Given a field enumeration, traverse the product of that list with itself. Keep a seed of
maximum score and return its vertex-side function, its weight and its total edge inspections.
The all-zero fallback is used only for an empty seed enumeration. Field coordinates and
the additive functional are inputs to the algorithm, not oracles for finding a good seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.1, Algorithm 3.20, p. 63,
and §3.6, Problem 3.4(2), p. 75; exhaustive selection is the source strategy. This algorithm scans
the smaller field-seed family with weighted edges. -/
def solve {q : ℕ} (e : Fin q ≃ F) (ℓ : F →+ ZMod 2) (es : List (Fin N × Fin N × ℕ)) :
    (Fin N → ZMod 2) × ℕ × ℕ :=
  let entries := List.ofFn e
  let r := search ℓ es (entries.product entries)
  (side (N := N) ℓ r.1, r.2)

/-- **The returned function realizes the best weight.**
For a $q$-element field the chosen discrete cut attains its reported weight, dominates the
score of every seed and costs exactly $q^2 M$ edge inspections on a list of $M$ entries.
This is not a count of field operations or of memory bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(2), p. 75;
the exercise requests time and space bounds. The formal cost here counts only the complete scans.
-/
theorem solve_spec {q : ℕ} (e : Fin q ≃ F) (ℓ : F →+ ZMod 2) (es : List (Fin N × Fin N × ℕ)) :
    let r := solve e ℓ es
    (scan r.1 es).1 = r.2.1 ∧ (∀ s, (scan (side ℓ s) es).1 ≤ r.2.1) ∧
      r.2.2 = q ^ 2 * es.length := by
  let ls := List.ofFn e
  have hall (s : F × F) : s ∈ ls.product ls := List.mem_product.mpr
    ⟨List.mem_ofFn.mpr (e.surjective _), List.mem_ofFn.mpr (e.surjective _)⟩
  obtain ⟨H1, H2, H3⟩ := search_spec ℓ es (ls.product ls)
  refine ⟨H1 (List.ne_nil_of_mem (hall 0)), fun s ↦ H2 s (hall s), ?_⟩
  change (search ℓ es (ls.product ls)).2.2 = q ^ 2 * es.length
  rw [H3]; have hh : (ls.product ls).length = ls.length * ls.length := List.length_product ..
  rw [hh]; simp [ls, sq]

private lemma weighted [Fintype F] (ℓ : F →+ ZMod 2) (hz : ∃ z, ℓ z = 1)
    (es : List (Edge N)) (hn : ∀ e ∈ es, e.1 ≠ e.2.1) :
    Fintype.card F * (Fintype.card F - (width N - 1)) * (es.map (fun e ↦ e.2.2)).sum ≤
      2 * ∑ s : F × F, (scan (side ℓ s) es).1 := by
  classical
  induction es with
  | nil => simp [scan]
  | cons e es ih =>
    rcases e with ⟨v, w, b⟩
    have hv := hn (v, w, b) (.head _)
    have h := collision_bound (F := F) hv
    have hc := crossings ℓ hz v w
    change 2 * _ = Fintype.card F * (Fintype.card F - collisions (F := F) v w) at hc
    specialize ih (fun e he ↦ hn e (.tail _ he))
    simp only [List.map_cons, List.sum_cons, scan, sum_add_distrib, Nat.mul_add]
    apply add_le_add _ ih
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, Nat.cast_id,
      ← Nat.mul_assoc, hc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _))

/-- **Weighted approximation on loopless multigraphs.**
For $N$ named vertices put $l=\lceil\log_2 N\rceil$. With $q$ field elements the chosen cut
has weight $S$ satisfying $2qS\ge(q-(l-1))W$ with truncated natural subtraction, where $W$
is total edge weight. The bound follows from root counting on each nonloop edge, not from
assuming independent vertex bits. In particular the guarantee also holds for parallel edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(2), p. 75;
the book asks for a near-half unweighted cut. The explicit weighted integer bound is proved here
for the constructed seed enumeration. -/
theorem cut_bound {q : ℕ} (e : Fin q ≃ F) (ℓ : F →+ ZMod 2)
    (hz : ∃ z, ℓ z = 1) (es : List (Fin N × Fin N × ℕ)) (hn : ∀ edge ∈ es, edge.1 ≠ edge.2.1) :
    (q - (Nat.clog 2 N - 1)) * (es.map (fun edge ↦ edge.2.2)).sum ≤
      2 * q * (scan (solve e ℓ es).1 es).1 := by
  classical
  let := Fintype.ofEquiv (Fin q) e
  obtain ⟨hs, hm, _⟩ := solve_spec e ℓ es
  have hq : Fintype.card F = q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  have H := weighted ℓ hz es hn
  have hle := sum_le_sum (s := univ) (fun s _ ↦ hm s)
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_id, hq] at hle
  rw [hq] at H
  have hh := H.trans (Nat.mul_le_mul_left 2 hle)
  rw [hs]; have hp : 0 < q := hq ▸ Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left (c := q) _ hp
  nlinarith only [hh]

private lemma dyadic (H : ℕ) (hh : 1 < H) : let s := Nat.clog 2 (H ^ 2)
    0 < s ∧ H ^ 2 ≤ 2 ^ s ∧ 2 ^ s ≤ 2 * H ^ 2 := by
  intro s; have h2 : 1 < H ^ 2 := one_lt_pow₀ hh (by decide)
  have hs := Nat.clog_pos (by decide : 1 < 2) h2
  refine ⟨hs, Nat.le_pow_clog (by decide) _, ?_⟩
  have eq : s.pred + 1 = s := Nat.succ_pred_eq_of_pos hs
  have hlt : 2 ^ s.pred < H ^ 2 := Nat.pow_pred_clog_lt_self 2 h2
  calc 2 ^ s = 2 ^ s.pred * 2 := by rw [← pow_succ]; exact congrArg (fun k : ℕ ↦ 2 ^ k) eq.symm
       _ ≤ _ := by omega

/-- **Dyadic tuning on actual finite fields.**
Put $H=2+\lceil\log_2 N\rceil$ and take the binary extension degree $s=\lceil\log_2 H^2\rceil$.
There exist a field enumeration and a functional such that every loopless weighted edge
list yields a cut of weight at least $(1/2-1/(2H))W$, stated without division below. At
most $4H^4 M$ edge inspections suffice. Thus the loss tends to zero as $N$ grows and the
inspection overhead is polylogarithmic. The field representation is not constructed with
machine-cost guarantees.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(2), p. 75;
it asks for near-half weight in $M\,\mathrm{polylog}(N)$ time and logarithmic space. Here a
particular loss and a count of scans are proved, without those bit-cost or space claims. -/
theorem tuned (N : ℕ) : let H := Nat.clog 2 N + 2
    let s := Nat.clog 2 (H ^ 2)
    ∃ (e : Fin (2 ^ s) ≃ GaloisField 2 s) (ℓ : GaloisField 2 s →+ ZMod 2),
      ∀ es : List (Fin N × Fin N × ℕ), (∀ edge ∈ es, edge.1 ≠ edge.2.1) →
      let r := solve e ℓ es
      (H - 1) * (es.map (fun edge ↦ edge.2.2)).sum ≤ 2 * H * (scan r.1 es).1 ∧
      r.2.2 ≤ 4 * H ^ 4 * es.length := by
  classical
  intro H s
  obtain ⟨hs, hlo, hhi⟩ := dyadic H (by dsimp [H]; omega)
  let K := GaloisField 2 s; let q := 2 ^ s
  let := Fintype.ofFinite K
  have hcard : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s hs.ne'
  let e : Fin q ≃ K := Fintype.equivOfCardEq (by simp [hcard])
  let bas := Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hs.ne')
  let i : Fin s := ⟨0, hs⟩
  let ℓ := (bas.coord i).toAddMonoidHom
  have one : ℓ (bas i) = 1 := by simp [ℓ, Module.Basis.coord_apply]
  refine ⟨e, ℓ, fun es hn ↦ ?_⟩
  have bound := cut_bound e ℓ ⟨_, one⟩ es hn
  let w := (es.map (fun edge ↦ edge.2.2)).sum
  let cut := (scan (solve e ℓ es).1 es).1
  change (q - (width N - 1)) * w ≤ 2 * q * cut at bound
  have hwidth : width N - 1 ≤ H := by dsimp [H, width]; omega
  change H ^ 2 ≤ q at hlo; change q ≤ 2 * H ^ 2 at hhi
  have hmul : H * (width N - 1) ≤ q :=
    (Nat.mul_le_mul_left H hwidth).trans (by simpa [sq] using hlo)
  have hp : 0 < H := by dsimp [H]; omega
  have hsub : width N - 1 ≤ q := le_trans (Nat.le_mul_of_pos_left _ hp) hmul
  have factor : (H - 1) * q ≤ H * (q - (width N - 1)) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul]; omega
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := q) _ (Nat.two_pow_pos _)
    change q * ((H - 1) * w) ≤ q * (2 * H * cut)
    calc q * ((H - 1) * w) = ((H - 1) * q) * w := by ring
         _ ≤ (H * (q - (width N - 1))) * w := Nat.mul_le_mul_right _ factor
         _ = H * ((q - (width N - 1)) * w) := by ring
         _ ≤ H * (2 * q * cut) := Nat.mul_le_mul_left H bound
         _ = _ := by ring
  · rw [(solve_spec e ℓ es).2.2]; apply Nat.mul_le_mul_right
    calc q ^ 2 ≤ (2 * H ^ 2) ^ 2 := Nat.pow_le_pow_left hhi _
         _ = _ := by ring

end Combinatorics.SeedCut
