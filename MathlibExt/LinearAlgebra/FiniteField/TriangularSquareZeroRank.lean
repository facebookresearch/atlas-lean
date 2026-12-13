/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strictly upper-triangular square-zero matrices by rank

Adjoin a column and a zero bottom row. The new column must lie in the old kernel for the
square to vanish; precisely the columns in the old image leave the rank unchanged.
-/

namespace Matrix.TriangularSquareZero

open Module Submodule LinearMap

variable {K : Type*} [Field K] {n : ℕ}

private abbrev M (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev V (K : Type*) (n : ℕ) := Fin n → K
private abbrev Strict (A : M K n) := ∀ i j, j ≤ i → A i j = 0
private abbrev Good (K : Type*) [Field K] (n : ℕ) := {A : M K n // Strict A ∧ A ^ 2 = 0}

private def pad : V K n →ₗ[K] V K (n + 1) where
  toFun x := Fin.snoc (α := fun _ => K) x 0
  map_add' _ _ := by funext i; cases i using Fin.lastCases <;> simp [Fin.snoc]
  map_smul' _ _ := by funext i; cases i using Fin.lastCases <;> simp [Fin.snoc]

private theorem pad_inj : Function.Injective (pad : V K n →ₗ[K] _) := by
  intro x y h; funext i
  simpa only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] using congrFun h i.castSucc

private def border (A : M K n) (c : V K n) : M K (n + 1) :=
  Matrix.of fun i j => pad (Fin.snoc (α := fun _ => V K n) A.col c j) i

@[simp] private theorem border_old (A : M K n) (c : V K n) (i j : Fin n) :
    border A c i.castSucc j.castSucc = A i j := by simp [border, pad]

@[simp] private theorem border_col (A : M K n) (c : V K n) (i : Fin n) :
    border A c i.castSucc (Fin.last n) = c i := by simp [border, pad]

@[simp] private theorem border_last (A : M K n) (c : V K n) (j) :
    border A c (Fin.last n) j = 0 := by simp [border, pad]

private theorem strict_border (A : M K n) (c : V K n) : Strict (border A c) ↔ Strict A := by
  constructor
  · intro h i j hij; simpa only [border_old] using h i.castSucc j.castSucc hij
  · intro h i j hij
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (not_le_of_gt i.castSucc_lt_last hij).elim
      | cast j => simpa only [border_old] using h i j hij

private theorem border_square (A : M K n) (c : V K n) :
    border A c ^ 2 = border (A ^ 2) (A *ᵥ c) := by
  ext i j
  cases i using Fin.lastCases with
  | last => simp [pow_two, Matrix.mul_apply]
  | cast i =>
    cases j using Fin.lastCases <;>
      simp [pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

private theorem square_iff (A : M K n) (c : V K n) :
    border A c ^ 2 = 0 ↔ A ^ 2 = 0 ∧ c ∈ A.mulVecLin.ker := by
  rw [border_square]
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j => by simpa using congrFun (congrFun h i.castSucc) j.castSucc,
      funext fun i => by simpa using congrFun (congrFun h i.castSucc) (Fin.last n)⟩
  · rintro ⟨hA, hc⟩
    change A *ᵥ c = 0 at hc
    rw [hA, hc]; ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

open scoped Classical in
private theorem border_rank (A : M K n) (c : V K n) : (border A c).rank =
    if c ∈ A.mulVecLin.range then A.rank else A.rank + 1 := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let D := S ⊔ Submodule.span K {c}
  have hspan : Submodule.span K (Set.range (border A c).col) = D.map pad := by
    change Submodule.span K (Set.range (pad ∘ Fin.snoc (α := fun _ => V K n) A.col c)) = _
    rw [Set.range_comp, ← Submodule.map_span, Fin.range_snoc, Submodule.span_insert, sup_comm]
  rw [rank_eq_finrank_span_cols, hspan, ← (Submodule.equivMapOfInjective pad pad_inj D).finrank_eq,
    Matrix.range_mulVecLin, A.rank_eq_finrank_span_cols]
  change finrank K (S ⊔ Submodule.span K {c} : Submodule K (V K n)) =
    if c ∈ S then finrank K S else finrank K S + 1
  split_ifs with hc
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr hc)]
  · exact Submodule.finrank_sup_span_singleton hc

private def split : Good K (n + 1) ≃ Σ A : Good K n, A.val.mulVecLin.ker := by
  let small (B : M K (n + 1)) : M K n := B.submatrix Fin.castSucc Fin.castSucc
  let col (B : M K (n + 1)) : V K n := fun i => B i.castSucc (Fin.last n)
  have rebuild (B : Good K (n + 1)) : border (small B.val) (col B.val) = B.val := by
    ext i j
    cases i using Fin.lastCases with
    | last => rw [border_last, B.prop.1 _ _ (Fin.le_last j)]
    | cast i => cases j using Fin.lastCases <;> simp [small, col]
  let pack (B : Good K (n + 1)) : Σ A : Good K n, A.val.mulVecLin.ker := by
    have hs := (strict_border (small B.val) (col B.val)).mp (by rw [rebuild]; exact B.prop.1)
    have hz := (square_iff (small B.val) (col B.val)).mp (by rw [rebuild]; exact B.prop.2)
    exact ⟨⟨small B.val, hs, hz.1⟩, ⟨col B.val, hz.2⟩⟩
  refine ⟨pack, fun z => ⟨border z.1.val z.2.val, (strict_border ..).mpr z.1.prop.1,
    (square_iff ..).mpr ⟨z.1.prop.2, z.2.prop⟩⟩, fun B => Subtype.ext (rebuild B), ?_⟩
  rintro ⟨⟨A, hA⟩, ⟨c, hc⟩⟩
  have h₁ : small (border A c) = A := Matrix.ext fun _ _ => border_old ..
  have h₂ : col (border A c) = c := funext fun _ => border_col ..
  apply Sigma.ext (Subtype.ext h₁)
  generalize_proofs
  grind

private noncomputable abbrev count (K : Type*) [Field K] (n r : ℕ) :=
  Nat.card {A : Good K n // A.val.rank = r}

private theorem flat (K : Type*) [Field K] (n r : ℕ) :
    Nat.card {A : M K n // Strict A ∧ A ^ 2 = 0 ∧ A.rank = r} = count K n r := by
  apply Nat.card_congr
  exact ⟨fun x => ⟨⟨x.val, x.prop.1, x.prop.2.1⟩, x.prop.2.2⟩,
    fun x => ⟨x.val.val, x.val.prop.1, x.val.prop.2, x.prop⟩, fun _ => rfl, fun _ => rfl⟩

private theorem fiber [Finite K] (A : Good K n) (r : ℕ) :
    Nat.card {c : A.val.mulVecLin.ker // (border A.val c.val).rank = r + 1} =
      (if A.val.rank = r + 1 then (Nat.card K) ^ (r + 1) else 0) +
      (if A.val.rank = r then (Nat.card K) ^ (n - r) - (Nat.card K) ^ r else 0) := by
  classical
  let R := A.val.mulVecLin.range
  let H := A.val.mulVecLin.ker
  have hRH : R ≤ H := LinearMap.range_le_ker_iff.mpr (by
    rw [← Matrix.mulVecLin_mul, ← pow_two, A.prop.2]; simp)
  let P := R.submoduleOf H
  have hR : Nat.card P = Nat.card K ^ A.val.rank := by
    rw [Nat.card_congr (submoduleOfEquivOfLe hRH).toEquiv, Module.natCard_eq_pow_finrank (K := K)]
    rfl
  have hd := A.val.mulVecLin.finrank_range_add_finrank_ker
  change A.val.rank + finrank K H = finrank K (Fin n → K) at hd
  rw [finrank_fin_fun] at hd
  have hH : Nat.card H = Nat.card K ^ (n - A.val.rank) := by
    rw [Module.natCard_eq_pow_finrank (K := K), show finrank K H = n - A.val.rank by omega]
  have hout : Nat.card {c : H // c.val ∉ R} = Nat.card K ^ (n - A.val.rank) -
      Nat.card K ^ A.val.rank :=
    (Set.ncard_compl (P : Set H) (Set.toFinite _)).trans (congrArg₂ Nat.sub hH hR)
  simp_rw [border_rank, ite_eq_iff]
  by_cases h : A.val.rank = r + 1
  · have h' : A.val.rank ≠ r := by omega
    have hin : Nat.card {c : H // c.val ∈ R} = Nat.card K ^ A.val.rank := hR
    simpa [h, h', R, H] using hin
  · by_cases h' : A.val.rank = r
    · simpa [h, h', R, H] using hout
    · simp [h, h']

private theorem sum_rank [Fintype (Good K n)] (r a : ℕ) :
    (∑ A : Good K n, if A.val.rank = r then a else 0) = a * count K n r := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem recurrence (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    count K (n + 1) (r + 1) = (Nat.card K) ^ (r + 1) * count K n (r + 1) +
      ((Nat.card K) ^ (n - r) - (Nat.card K) ^ r) * count K n r := by
  classical
  let _ := Fintype.ofFinite (Good K n)
  let F (A : Good K n) := {c : A.val.mulVecLin.ker // (border A.val c.val).rank = r + 1}
  let e : (Σ A : Good K n, F A) ≃ {B : Good K (n + 1) // B.val.rank = r + 1} := by
    let g : (Σ A : Good K n, F A) ≃ {z : Σ A : Good K n, A.val.mulVecLin.ker //
        (border z.1.val z.2.val).rank = r + 1} := {
      toFun := fun z => ⟨⟨z.1, z.2.val⟩, z.2.prop⟩
      invFun := fun z => ⟨z.val.1, z.val.2, z.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact g.trans (split.symm.subtypeEquiv (fun _ => Iff.rfl))
  rw [count, ← Nat.card_congr e, Nat.card_sigma]
  simp_rw [show ∀ A : Good K n, Nat.card (F A) = _ from fun A => fiber A r]
  rw [Finset.sum_add_distrib, sum_rank, sum_rank]

private theorem rank_zero (K : Type*) [Field K] (n : ℕ) : count K n 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨0, fun _ _ _ => rfl, by simp⟩, by simp⟩, ?_⟩
  intro A
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.toLin'.injective
  have h := A.prop
  change finrank K A.val.val.toLin'.range = 0 at h
  simpa only [map_zero, LinearMap.range_eq_bot] using Submodule.finrank_eq_zero.mp h

private theorem size_zero (K : Type*) [Field K] (r : ℕ) : count K 0 (r + 1) = 0 := by
  have : IsEmpty {A : Good K 0 // A.val.rank = r + 1} := ⟨fun A => by
    have h := A.val.val.rank_le_width
    rw [A.prop] at h; omega⟩
  exact Nat.card_of_isEmpty

end Matrix.TriangularSquareZero

namespace Matrix

open TriangularSquareZero

/-- **Ranks of strictly upper-triangular square-zero matrices.** Let $T(n,r)$ count the
strictly upper-triangular $n$-by-$n$ matrices over a field of order $q$ such that $A^2=0$ and
$\operatorname{rank}A=r$. Then $T(n,0)=1$, $T(0,r+1)=0$, and

$$T(n+1,r+1)=q^{r+1}T(n,r+1)+(q^{n-r}-q^r)T(n,r).$$

The second term vanishes if $2r>n$, since there is then no square-zero matrix of rank $r$.

Source: M. Yip, *Rook placements and Jordan forms of upper-triangular nilpotent matrices*,
Electronic Journal of Combinatorics 25 (2018), no. 1, Paper P1.68,
[DOI](https://doi.org/10.37236/6888), read in
[arXiv:1703.00057v1](https://arxiv.org/pdf/1703.00057v1#page=6), §2.1, (6), Lemma 2.7 and
Theorem 2.8, p. 6. Yip counts extensions of a given leading block by Jordan type and attributes
the general recurrence to Borodin's Division Theorem (§2, p. 3). The displayed rank recurrence
is its specialization to blocks of sizes one and two, derived here. -/
public theorem natCard_strictUpper_squareZero_rank_recurrence (K : Type*) [Field K] [Finite K]
    (n r : ℕ) :
    let T := fun d k : ℕ => Nat.card {A : Matrix (Fin d) (Fin d) K //
      (∀ i j, j ≤ i → A i j = 0) ∧ A ^ 2 = 0 ∧ A.rank = k}
    let q := Nat.card K
    T n 0 = 1 ∧ T 0 (r + 1) = 0 ∧
      T (n + 1) (r + 1) = q ^ (r + 1) * T n (r + 1) + (q ^ (n - r) - q ^ r) * T n r := by
  dsimp only
  simpa only [flat] using
    And.intro (TriangularSquareZero.rank_zero K n) ⟨size_zero K r, recurrence K n r⟩

end Matrix
