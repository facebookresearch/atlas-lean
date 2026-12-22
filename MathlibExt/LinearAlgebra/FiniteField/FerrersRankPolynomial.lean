/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Factorization of the Ferrers-board rank polynomial

Append the last column and combine the two possible ranks in a falling-product basis. The
result factors into linear polynomials. At a single field order larger than one, their roots
with multiplicity recover the signed height shifts, hence the entire rank distribution.
-/

namespace Matrix.FerrersRankPoly

open Module Polynomial

open scoped Polynomial

private abbrev Board (K : Type*) [Field K] (m : ℕ) {n : ℕ} (b : Fin n → ℕ) :=
  {A : Matrix (Fin m) (Fin n) K // ∀ i j, b j ≤ i.val → A i j = 0}

private abbrev Col (K : Type*) [Field K] (m h : ℕ) :=
  {v : Fin m → K // ∀ i : Fin m, h ≤ i.val → v i = 0}

section
variable {K : Type*} [Field K] {m n : ℕ} (b : Fin (n + 1) → ℕ)

private def snocBoard (A : Board K m (fun j : Fin n ↦ b j.castSucc))
    (v : Col K m (b (Fin.last n))) : Board K m b :=
  ⟨Matrix.of (fun i j ↦ Fin.snoc (α := fun _ ↦ Fin m → K) A.val.col v.val j i), by
    intro i j
    cases j using Fin.lastCases with
    | last => simpa only [Matrix.of_apply, Fin.snoc_last] using v.property i
    | cast j =>
      simpa only [Matrix.of_apply, Fin.snoc_castSucc, Matrix.col_apply] using A.property i j⟩

private def splitEquiv : Board K m b ≃
    Board K m (fun j : Fin n ↦ b j.castSucc) × Col K m (b (Fin.last n)) where
  toFun M := (⟨Matrix.of (fun i j ↦ M.val i j.castSucc), fun i j ↦ M.property i j.castSucc⟩,
    ⟨M.val.col (Fin.last n), fun i ↦ M.property i (Fin.last n)⟩)
  invFun p := snocBoard b p.1 p.2
  left_inv M := by
    apply Subtype.ext
    ext i j
    cases j using Fin.lastCases <;>
      simp only [snocBoard, Matrix.of_apply, Fin.snoc_last (α := fun _ ↦ Fin m → K),
        Fin.snoc_castSucc (α := fun _ ↦ Fin m → K), Matrix.col_apply]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp only [snocBoard, Matrix.of_apply, Fin.snoc_castSucc (α := fun _ ↦ Fin m → K),
        Matrix.col_apply]
    · apply Subtype.ext
      funext i
      simp only [snocBoard, Matrix.col_apply, Matrix.of_apply,
        Fin.snoc_last (α := fun _ ↦ Fin m → K)]

private theorem rank_snocBoard (A : Board K m (fun j : Fin n ↦ b j.castSucc))
    (v : Col K m (b (Fin.last n))) :
    (snocBoard b A v).val.rank = Module.finrank K
      ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank K (Submodule.span K (Set.range (Fin.snoc A.val.col v.val))) = _
  rw [Fin.range_snoc, Submodule.span_insert, sup_comm]

end

private def supported (K : Type*) [Field K] (m h : ℕ) : Submodule K (Fin m → K) where
  carrier := {v | ∀ i : Fin m, h ≤ i.val → v i = 0}
  zero_mem' := by simp
  add_mem' hx hy i hi := by simp [Pi.add_apply, hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [Pi.smul_apply, hx i hi]

private def colEquiv (K : Type*) [Field K] {m h : ℕ} (hm : h ≤ m) :
    Col K m h ≃ (Fin h → K) where
  toFun v i := v.val (i.castLE hm)
  invFun f := ⟨fun i ↦ if hi : i.val < h then f ⟨i.val, hi⟩ else 0,
    fun i hi ↦ by simp [not_lt.mpr hi]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val < h
    · simp [hi, Fin.castLE]
    · simp [hi, v.property i (not_lt.mp hi)]
  right_inv f := by funext i; simp [Fin.castLE, i.isLt]


private noncomputable def falling (q : ℚ) (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range k, (1 - X * C (q ^ i))

private noncomputable def factors (q : ℚ) {n : ℕ} (h : Fin n → ℕ) : ℚ[X] :=
  ∏ i : Fin n, (C (q ^ h i) - X * C (q ^ i.val))

private noncomputable abbrev count (K : Type*) [Field K] (m : ℕ) {n : ℕ} (h : Fin n → ℕ) (r : ℕ) :=
  Nat.card {A : Matrix (Fin m) (Fin n) K // (∀ i j, h j ≤ i.val → A i j = 0) ∧ A.rank = r}

attribute [local instance] Fintype.ofFinite

open scoped Classical in
private theorem weighted_ite {U : Type*} [Fintype U] (p : U → Prop) [DecidablePred p]
    (a b : ℚ[X]) : (∑ x : U, if p x then a else b) =
    (Nat.card {x // p x} : ℚ[X]) * a + (Nat.card {x // ¬ p x} : ℚ[X]) * b := by
  classical
  rw [Finset.sum_ite]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

open scoped Classical in
private theorem column_sum {K : Type*} [Field K] [Finite K] {m n : ℕ} (b : Fin (n + 1) → ℕ)
    (hb : Monotone b) (hm : b (Fin.last n) ≤ m) (A : Board K m (Fin.init b)) :
    let q : ℚ := Nat.card K
    let h := b (Fin.last n)
    (∑ v : Col K m h, falling q (n + 1 - (snocBoard b A v).val.rank)) =
      falling q (n - A.val.rank) * (C (q ^ h) - X * C (q ^ n)) := by
  classical
  let h := b (Fin.last n)
  let S := Submodule.span K (Set.range A.val.col)
  let T := supported K m h
  let r := A.val.rank
  let Q := Nat.card K
  let q : ℚ := Q
  have hST : S ≤ T := Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩; intro i hi; exact A.prop i j ((hb (Fin.le_last _)).trans hi))
  let P := S.comap T.subtype
  let e : P ≃ S := {
    toFun := fun v => ⟨v.val.val,v.prop⟩
    invFun := fun v => ⟨⟨v.val,hST v.prop⟩,v.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hP : Nat.card P = Q ^ r := by
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), ← A.val.rank_eq_finrank_span_cols]
  have hT : Nat.card T = Q ^ h := by
    change Nat.card (Col K m h) = _; rw [Nat.card_congr (colEquiv K hm), Nat.card_fun, Nat.card_fin]
  have hin : Nat.card {v : Col K m h // v.val ∈ S} = Q ^ r := hP
  have hout : Nat.card {v : Col K m h // v.val ∉ S} = Q ^ h - Q ^ r :=
    (Set.ncard_compl (P : Set T) (Set.toFinite _)).trans (congrArg₂ Nat.sub hT hP)
  have hle : Q ^ r ≤ Q ^ h := by
    rw [← hP, ← hT]; exact Nat.card_le_card_of_injective P.subtype P.subtype_injective
  have hrn : r ≤ n := A.val.rank_le_width
  have hrank (v : Col K m h) : (snocBoard b A v).val.rank = if v.val ∈ S then r else r+1 := by
    rw [rank_snocBoard b A v]; change finrank K (S ⊔ Submodule.span K {v.val} : Submodule K _) = _
    by_cases hv : v.val ∈ S
    · rw [ite_eq_left hv, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr hv)]
      exact A.val.rank_eq_finrank_span_cols.symm
    · rw [ite_eq_right hv, Submodule.finrank_sup_span_singleton hv,
        ← A.val.rank_eq_finrank_span_cols]
  have term (v : Col K m h) : falling q (n+1-(snocBoard b A v).val.rank) =
      if v.val ∈ S then falling q (n-r+1) else falling q (n-r) := by
    rw [hrank]; split_ifs <;> congr 1 <;> omega
  change (∑ v : Col K m h, falling q (n+1-(snocBoard b A v).val.rank)) = _
  simp_rw [term]; rw [weighted_ite, hin, hout, Nat.cast_sub hle]
  have hB : falling q (n-r+1) = falling q (n-r) * (1-X*C (q^(n-r))) := Finset.prod_range_succ ..
  have hq : C (q^r) * C (q^(n-r)) = (C (q^n) : ℚ[X]) := by
    rw [← C_mul, ← pow_add, Nat.add_sub_of_le hrn]
  rw [hB]; push_cast
  have hc (i : ℕ) : (Q : ℚ[X])^i = C (q^i) := by simp [q]
  rw [hc r, hc h]
  change _ = falling q (n-r) * (C (q^h) - X*C (q^n))
  linear_combination -(falling q (n-r)*X) * hq

open scoped Classical in
private theorem board_sum (K : Type*) [Field K] [Finite K] (m n : ℕ) (h : Fin n → ℕ)
    (hs : Monotone h) (hm : ∀ i, h i ≤ m) :
    (∑ A : Board K m h, falling (Nat.card K) (n-A.val.rank)) = factors (Nat.card K) h := by
  classical
  induction n with
  | zero =>
    have : Unique (Board K m h) := ⟨⟨⟨0,fun i j => Fin.elim0 j⟩⟩,
      fun _ => Subtype.ext (Subsingleton.elim ..)⟩
    simp [factors,falling]
  | succ n ih =>
    let q : ℚ := Nat.card K
    let old := Board K m (Fin.init h)
    let H := h (Fin.last n)
    have hpre : Monotone (Fin.init h) := fun _ _ hij => hs hij
    change (∑ A : Board K m h, falling q (n+1-A.val.rank)) = _
    rw [← (splitEquiv h).symm.sum_comp (fun A => falling q (n+1-A.val.rank)), Fintype.sum_prod_type]
    change (∑ A : old, ∑ v : Col K m H, falling q (n+1-(snocBoard h A v).val.rank)) = _
    have hc (A : old) : (∑ v : Col K m H, falling q (n+1-(snocBoard h A v).val.rank)) =
        falling q (n-A.val.rank) * (C (q^H) - X*C (q^n)) := column_sum h hs (hm _) A
    simp_rw [hc]; rw [← Finset.sum_mul, ih _ hpre (fun i => hm i.castSucc)]
    exact (Fin.prod_univ_castSucc (fun i : Fin (n + 1) => C (q^h i) - X*C (q^i.val))).symm

open scoped Classical in
private theorem assemble (K : Type*) [Field K] [Finite K] (m n : ℕ) (h : Fin n → ℕ)
    (hs : Monotone h) (hm : ∀ i, h i ≤ m) :
    (∑ k ∈ Finset.range (n + 1), (count K m h (n-k) : ℚ[X]) * falling (Nat.card K) k) =
      factors (Nat.card K) h := by
  classical
  let f (A : Board K m h) := n - A.val.rank
  let B := falling (Nat.card K : ℚ)
  have hcard (k : ℕ) (hk : k ≤ n) : (Finset.univ.filter (fun A => f A = k)).card =
      count K m h (n-k) := by
    let e : {A : Board K m h // f A = k} ≃ {A : Board K m h // A.val.rank = n-k} :=
      Equiv.subtypeEquivRight fun A => by dsimp [f]; have := A.val.rank_le_width; omega
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun A : Matrix (Fin m) (Fin n) K => ∀ i j, h j ≤ i.val → A i j = 0) (fun A => A.rank = n-k))
  rw [← board_sum K m n h hs hm]
  change _ = ∑ A, B (f A)
  rw [← Finset.sum_fiberwise_of_maps_to' (fun A (_ : A ∈ Finset.univ) =>
    Finset.mem_range.mpr (show f A < n + 1 by dsimp [f]; omega)) B]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.sum_const, nsmul_eq_mul, hcard _ (by simpa using hk)]

private abbrev shifts {n : ℕ} (h : Fin n → ℕ) : Multiset ℤ :=
  Finset.univ.val.map (fun i : Fin n => (h i : ℤ) - i.val)

private theorem roots_form (q : ℚ) (hq : 0 < q) {n : ℕ} (h : Fin n → ℕ) :
    factors q h = (∏ i : Fin n, C (-q^i.val)) *
      (((shifts h).map (fun z : ℤ => q^z)).map (fun a => X - C a)).prod := by
  have hz (i : Fin n) : q^(i.val) * q^((h i : ℤ) - i.val) = q^(h i) := by
    rw [← zpow_natCast q i.val, ← zpow_add₀ hq.ne', add_sub_cancel, zpow_natCast]
  have term (i : Fin n) : C (q^h i) - X*C (q^i.val) =
      C (-q^i.val) * (X-C (q^((h i : ℤ) - i.val))) := by
    rw [map_neg, ← hz i, map_mul]; ring
  unfold factors; simp_rw [term, Finset.prod_mul_distrib]; congr 1
  simp [shifts, Finset.prod, Function.comp_def]

private theorem product_iff (q : ℚ) (hq : 1 < q) {n : ℕ} (h g : Fin n → ℕ) :
    factors q h = factors q g ↔ shifts h = shifts g := by
  have hp : 0 < q := by linarith
  have hc : (∏ i : Fin n, (C (-q^i.val) : ℚ[X])) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro i _; simp [hp.ne']
  rw [roots_form q hp h, roots_form q hp g, mul_right_inj' hc]
  constructor
  · intro hh; have e := congrArg Polynomial.roots hh
    simp only [roots_multiset_prod_X_sub_C] at e
    exact Multiset.map_injective (zpow_right_injective₀ hp hq.ne') e
  · rintro he; rw [he]

private theorem eval_falling (q : ℚ) (t k : ℕ) :
    (falling q k).eval ((q^t)⁻¹) = ∏ j ∈ Finset.range k, (1 - (q^t)⁻¹ * q^j) := by
  simp [falling, eval_prod, eval_sub, eval_mul]

/-- Successively evaluate at `q⁻ᵗ`: higher falling products vanish and the diagonal one does not. -/
private theorem coefficient_unique {q : ℚ} (hq : 1 < q) (n : ℕ) (a b : ℕ → ℕ)
    (he : (∑ k ∈ Finset.range (n + 1), (a k : ℚ[X]) * falling q k) =
      ∑ k ∈ Finset.range (n + 1), (b k : ℚ[X]) * falling q k) (t : ℕ) (ht : t ≤ n) : a t = b t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let f (k : ℕ) := (falling q k).eval ((q^t)⁻¹)
    have hp : q ≠ 0 := by linarith
    have hz (k : ℕ) (hk : t < k) : f k = 0 := by
      dsimp only [f]; rw [eval_falling]; apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
      simp [hp]
    have hd : f t ≠ 0 := by
      dsimp only [f]; rw [eval_falling]; apply Finset.prod_ne_zero_iff.mpr
      intro j hj; apply sub_ne_zero.mpr
      have hlt := pow_lt_pow_right₀ hq (Finset.mem_range.mp hj)
      intro h; have hh := congrArg (q^t * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul, mul_one] at hh
      exact hlt.ne hh.symm
    have hsum := congrArg (Polynomial.evalRingHom ((q^t)⁻¹)) he
    simp only [map_sum, map_mul, map_natCast] at hsum
    change ∑ k ∈ Finset.range (n + 1), (a k : ℚ) * f k =
      ∑ k ∈ Finset.range (n + 1), (b k : ℚ) * f k at hsum
    have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
    rw [← Finset.add_sum_erase _ (fun k => (a k : ℚ)*f k) hm,
      ← Finset.add_sum_erase _ (fun k => (b k : ℚ)*f k) hm] at hsum
    have hr : (∑ k ∈ (Finset.range (n + 1)).erase t, (a k : ℚ)*f k) =
        ∑ k ∈ (Finset.range (n + 1)).erase t, (b k : ℚ)*f k := by
      apply Finset.sum_congr rfl; intro k hk
      by_cases hkt : k < t
      · rw [ih k hkt (hkt.le.trans ht)]
      · rw [hz k (by have := Finset.ne_of_mem_erase hk; omega), mul_zero, mul_zero]
    rw [hr] at hsum
    exact_mod_cast mul_right_cancel₀ hd (add_right_cancel hsum)

end Matrix.FerrersRankPoly

namespace Matrix

open Polynomial FerrersRankPoly
open scoped Polynomial

/-- **Rank polynomial of a Ferrers board.** Let $K$ be a finite field of order $q$ and let the
allowed rows in column $i$ of an $m\times n$ matrix be the first $h_i$ rows, with the heights
nondecreasing. Write $P_r$ for the number of supported matrices of rank $r$. For indeterminate
$X$, the sum of $P_{n-k}\prod_{j=0}^{k-1}(1-Xq^j)$ over $0\le k\le n$ is
$\prod_{i=0}^{n-1}(q^{h_i}-Xq^i)$, with columns indexed from zero.

Source: J. Haglund, *$q$-Rook Polynomials and Matrices over Finite Fields*, Advances in Applied
Mathematics 20 (1998), no. 4, 450–487, [DOI](https://doi.org/10.1006/aama.1998.0582), read in
[arXiv:math/9706219v1](https://arxiv.org/pdf/math/9706219v1#page=7), §2, Definition 1 and
Corollary 2, pp. 6–7. Haglund states the polynomial identity for boards in an $n\times n$
square. The rectangular extension is proved here. -/
public theorem ferrers_rank_polynomial (K : Type*) [Field K] [Finite K] (m n : ℕ)
    (h : Fin n → ℕ) (hs : Monotone h) (hm : ∀ i, h i ≤ m) :
    let q : ℚ := Nat.card K
    let P (r : ℕ) := Nat.card {A : Matrix (Fin m) (Fin n) K //
      (∀ i j, h j ≤ i.val → A i j = 0) ∧ A.rank = r}
    (∑ k ∈ Finset.range (n + 1), (P (n-k) : ℚ[X]) * ∏ j ∈ Finset.range k, (1-X*C (q^j))) =
      ∏ i : Fin n, (C (q^h i) - X*C (q^i.val)) := assemble K m n h hs hm

/-- **Rank-equivalent Ferrers boards at one field order.** For a fixed finite field of order
$q$ and two Ferrers boards with the same number of columns, all the matrix rank counts agree if
and only if the multisets of signed column-height shifts $h_i-i$ agree. Columns are indexed from
zero. The ambient numbers of rows may differ; the ground field is the same on both sides.

Source: J. Haglund, *$q$-Rook Polynomials and Matrices over Finite Fields*, Advances in Applied
Mathematics 20 (1998), no. 4, 450–487, [DOI](https://doi.org/10.1006/aama.1998.0582), read in
[arXiv:math/9706219v1](https://arxiv.org/pdf/math/9706219v1#page=2), §1, (2) and the following
paragraph, p. 2 (Garsia and Remmel's rook and $q$-rook equivalence via shifted heights), and §2,
Corollary 2, p. 7 (the finite-field matrix rank polynomial for square boards). The criterion for
matrix counts at a single fixed numeric $q$, including rectangular boards, is proved here. -/
public theorem ferrers_rank_counts_eq_iff_shifts (K : Type*) [Field K] [Finite K] (m l n : ℕ)
    (h g : Fin n → ℕ) (hs : Monotone h) (gs : Monotone g) (hm : ∀ i, h i ≤ m) (gl : ∀ i, g i ≤ l) :
    let P (d : ℕ) (b : Fin n → ℕ) (r : ℕ) := Nat.card {A : Matrix (Fin d) (Fin n) K //
      (∀ i j, b j ≤ i.val → A i j = 0) ∧ A.rank = r}
    (∀ r, P m h r = P l g r) ↔ Finset.univ.val.map (fun i : Fin n => (h i : ℤ) - i.val) =
      Finset.univ.val.map (fun i : Fin n => (g i : ℤ) - i.val) := by
  let q : ℚ := Nat.card K
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := K))
  change (∀ r, count K m h r = count K l g r) ↔ shifts h = shifts g
  rw [← product_iff q hq, ← assemble K m n h hs hm, ← assemble K l n g gs gl]
  constructor
  · intro he; simp_rw [he]
  · intro he r
    by_cases hr : r ≤ n
    · have hu := coefficient_unique hq n (fun k => count K m h (n-k)) (fun k => count K l g (n-k))
        he (n-r) (Nat.sub_le ..)
      simpa only [Nat.sub_sub_self hr] using hu
    · have hz (d : ℕ) (b : Fin n → ℕ) : count K d b r = 0 := by
        have : IsEmpty {A : Matrix (Fin d) (Fin n) K //
            (∀ i j, b j ≤ i.val → A i j = 0) ∧ A.rank = r} :=
          ⟨fun A => hr (A.prop.2 ▸ A.val.rank_le_width)⟩
        exact Nat.card_of_isEmpty
      rw [hz, hz]

end Matrix
