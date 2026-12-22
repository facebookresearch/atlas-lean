/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rank-one preservers of complex square matrices

A complex-linear bijection taking every matrix of rank one to a matrix of rank one acts by
invertible multiplication on the two sides, possibly after ordinary transposition. There is no
rank-preservation hypothesis on the inverse.

The proof looks at the image of each space of matrices supported on one row. It either has a
common left factor or has a common right factor. Different row spaces have zero intersection,
so these choices agree. After transposing if necessary, the maps on individual rows differ only
by scalars. Absorbing those scalars into the left matrix gives a single pair of factors.

## Main result

* `Matrix.preserves_rank_one_iff_mul_or_transpose`: the Marcus–Moyls classification.
-/

public section

namespace Matrix

open Module

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev E (n : ℕ) := M n ≃ₗ[ℂ] M n
private abbrev Pres (T : E n) := ∀ A : M n, A.rank = 1 → (T A).rank = 1
private abbrev outer (u v : V n) : M n := vecMulVec u v
private abbrev basisVec (i : Fin n) : V n := Pi.single i 1

private theorem coordinates {u : V n} (hu : u ≠ 0) : ∃ i, u i ≠ 0 := by
  by_contra! h; exact hu (funext h)

private theorem basisVec_ne (i : Fin n) : basisVec i ≠ 0 :=
  fun h ↦ one_ne_zero (by simpa [basisVec] using congrFun h i : (1 : ℂ) = 0)

private theorem rank_nonzero {A : M n} (ha : A ≠ 0) : 0 < A.rank := by
  rw [rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  by_contra! hh
  apply ha; apply Matrix.ext; intro i j
  let v : Submodule.span ℂ (Set.range A.col) := ⟨_, Submodule.subset_span ⟨j,rfl⟩⟩
  exact congrFun (congrArg Subtype.val (hh v)) i

private theorem factors {A : M n} (ha : A.rank ≤ 1) : ∃ u v : V n, A = outer u v := by
  rw [rank_eq_finrank_span_cols] at ha
  obtain ⟨u, hu⟩ := (finrank_le_one_iff (K := ℂ) (V := Submodule.span ℂ (Set.range A.col))).mp ha
  choose v hv using fun j ↦ hu ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨u.val, v, ?_⟩; apply Matrix.ext; intro i j
  have h := congrFun (congrArg Subtype.val (hv j)) i
  change v j * u.val i = A i j at h
  exact h.symm.trans (mul_comm _ _)

private theorem outer_rank {u v : V n} (hu : u ≠ 0) (hv : v ≠ 0) : (outer u v).rank = 1 := by
  have hlo := rank_nonzero (vecMulVec_ne_zero hu hv)
  exact le_antisymm (rank_vecMulVec_le _ _) hlo

private theorem low_image {T : E n} (hT : Pres T) (u v : V n) : (T (outer u v)).rank ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  exact (hT _ (outer_rank hu hv)).le

private def leftMap (u : V n) : V n →ₗ[ℂ] M n where
  toFun := outer u
  map_add' := vecMulVec_add u
  map_smul' c v := vecMulVec_smul c u v

private def rightMap (v : V n) : V n →ₗ[ℂ] M n where
  toFun := (outer · v)
  map_add' := fun x y ↦ add_vecMulVec x y v
  map_smul' c x := smul_vecMulVec c x v

private theorem left_inj {u : V n} (hu : u ≠ 0) : Function.Injective (leftMap u) := by
  obtain ⟨i, hi⟩ := coordinates hu
  intro x y he; funext j; exact mul_left_cancel₀ hi (congrFun (congrFun he i) j)

private theorem right_inj {v : V n} (hv : v ≠ 0) : Function.Injective (rightMap v) := by
  obtain ⟨j, hj⟩ := coordinates hv
  intro x y he; funext i; exact mul_right_cancel₀ hj (congrFun (congrFun he i) j)

private theorem proportional {x : V n} (hx : x ≠ 0) (w : V n)
    (hm : ∀ i j, x i * w j - x j * w i = 0) : ∃ c : ℂ, w = c • x := by
  obtain ⟨i, hi⟩ := coordinates hx
  refine ⟨w i / x i, ?_⟩; funext j; change w j = _ * x j
  field_simp; linear_combination hm i j

-- Expanding a two-by-two minor of a sum of outer products yields a left minor times a right
-- minor. If the sum has rank at most one, at least one pair of factors is proportional.
private theorem align {x y : V n} (hx : x ≠ 0) (hy : y ≠ 0) (w z : V n)
    (hs : (outer x y + outer w z).rank ≤ 1) :
    (∃ c : ℂ, w = c • x) ∨ (∃ c : ℂ, z = c • y) := by
  obtain ⟨u,v,he⟩ := factors hs
  by_cases h : ∀ i j, x i * w j - x j * w i = 0
  · exact Or.inl (proportional hx _ h)
  push Not at h; obtain ⟨i,j,hij⟩ := h
  right; apply proportional hy
  intro k l
  have ent (p q) : x p * y q + w p * z q = u p * v q := congrFun (congrFun he p) q
  have e : (x i * w j - x j * w i) * (y k * z l - y l * z k) = 0 := by
    calc
      _ = (x i * y k + w i * z k) * (x j * y l + w j * z l) -
          (x i * y l + w i * z l) * (x j * y k + w j * z k) := by ring
      _ = 0 := by simp only [ent]; ring
  exact (mul_eq_zero.mp e).resolve_left hij

private theorem union_subspaces {W L R : Submodule ℂ (M n)}
    (h : ∀ A ∈ W, A ∈ L ∨ A ∈ R) : W ≤ L ∨ W ≤ R := by
  by_cases hl : W ≤ L
  · exact Or.inl hl
  right
  obtain ⟨X,hX,hXL⟩ := Set.not_subset.mp hl
  have hXR := (h X hX).resolve_left hXL
  intro Y hY; by_contra hy
  have hYL := (h Y hY).resolve_right hy
  rcases h (X+Y) (W.add_mem hX hY) with hsum | hsum
  · exact hXL (by simpa using L.sub_mem hsum hYL)
  · exact hy (by simpa using R.sub_mem hsum hXR)

-- The maximal rank-at-most-one matrix spaces are the two rulings: all outer products with
-- one fixed nonzero left or right factor. We only need this at dimension n.
private theorem ruling {W : Submodule ℂ (M n)} (hw : finrank ℂ W = n) (hn : 0 < n)
    (hr : ∀ A ∈ W, A.rank ≤ 1) :
    (∃ p : V n, p ≠ 0 ∧ W = (leftMap p).range) ∨
      (∃ q : V n, q ≠ 0 ∧ W = (rightMap q).range) := by
  obtain ⟨X,hX⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp (hw ▸ hn) : ∃ x : W, x ≠ 0)
  obtain ⟨x,y,hxy⟩ := factors (hr X X.property)
  have hne : outer x y ≠ 0 := fun hh ↦ hX (Subtype.ext (hxy.trans hh))
  have ⟨hx,hy⟩ := not_or.mp (vecMulVec_eq_zero.not.mp hne)
  have cover (Y) (hY : Y ∈ W) : Y ∈ (leftMap x).range ∨ Y ∈ (rightMap y).range := by
    obtain ⟨w,z,hyz⟩ := factors (hr Y hY)
    have hs := hr _ (W.add_mem X.property hY); rw [hxy,hyz] at hs
    rcases align hx hy w z hs with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine Or.inl ⟨c • z, ?_⟩
      rw [hyz, hc]
      change vecMulVec x (c • z) = vecMulVec (c • x) z
      rw [vecMulVec_smul, smul_vecMulVec]
    · refine Or.inr ⟨c • w, ?_⟩
      rw [hyz, hc]
      change vecMulVec (c • w) y = vecMulVec w (c • y)
      rw [smul_vecMulVec, vecMulVec_smul]
  rcases union_subspaces cover with hl | hr
  · exact Or.inl ⟨x, hx, Submodule.eq_of_le_of_finrank_eq hl (by
      rw [hw, LinearMap.finrank_range_of_inj (left_inj hx), Module.finrank_pi, Fintype.card_fin])⟩
  · exact Or.inr ⟨y, hy, Submodule.eq_of_le_of_finrank_eq hr (by
      rw [hw, LinearMap.finrank_range_of_inj (right_inj hy), Module.finrank_pi, Fintype.card_fin])⟩

private abbrev RowForm (T : E n) (i : Fin n) : Prop :=
  ∃ p : V n, p ≠ 0 ∧ ∃ f : V n ≃ₗ[ℂ] V n, ∀ v, T (outer (basisVec i) v) = outer p (f v)

private abbrev ColForm (T : E n) (i : Fin n) : Prop :=
  ∃ q : V n, q ≠ 0 ∧ ∃ f : V n ≃ₗ[ℂ] V n, ∀ v, T (outer (basisVec i) v) = outer (f v) q

private theorem parametrize (a b : V n →ₗ[ℂ] M n) (ha : Function.Injective a)
    (hb : Function.Injective b) (he : a.range = b.range) :
    ∃ f : V n ≃ₗ[ℂ] V n, ∀ v, a v = b (f v) := by
  refine ⟨((LinearEquiv.ofInjective a ha).trans (LinearEquiv.ofEq _ _ he)).trans
    (LinearEquiv.ofInjective b hb).symm, fun v ↦ ?_⟩
  simp

private theorem row_or_col {T : E n} (hT : Pres T) (i : Fin n) : RowForm T i ∨ ColForm T i := by
  let a := T.toLinearMap.comp (leftMap (basisVec i))
  have ha : Function.Injective a := T.injective.comp (left_inj (basisVec_ne i))
  have hd : finrank ℂ a.range = n := by rw [LinearMap.finrank_range_of_inj ha, Module.finrank_pi,
                                              Fintype.card_fin]
  rcases ruling hd (Nat.zero_lt_of_lt i.isLt) (fun _ ⟨v, hv⟩ ↦ hv ▸ low_image hT (basisVec i) v)
    with ⟨p, hp, he⟩ | ⟨q, hq, he⟩
  · exact Or.inl ⟨p, hp, parametrize a _ ha (left_inj hp) he⟩
  · exact Or.inr ⟨q, hq, parametrize a _ ha (right_inj hq) he⟩

-- Distinct input row spaces intersect only in zero. In contrast, a fixed-left ruling and a
-- fixed-right ruling intersect in the nonzero outer product of the two fixed factors.
private theorem separate (T : E n) {i j : Fin n} (hij : i ≠ j) {x y : V n}
    (he : T (outer (basisVec i) x) = T (outer (basisVec j) y)) : x = 0 := by
  funext k
  simpa [basisVec, vecMulVec_apply, Pi.single_apply, hij, hij.symm] using
    congrFun (congrFun (T.injective he) i) k

private theorem orientations {T : E n} (hT : Pres T) :
    (∀ i, RowForm T i) ∨ (∀ i, ColForm T i) := by
  by_cases hall : ∀ i, RowForm T i
  · exact Or.inl hall
  obtain ⟨i, hi⟩ := not_forall.mp hall
  obtain hcol := (row_or_col hT i).resolve_left hi
  right; intro j; by_cases he : j = i
  · exact he ▸ hcol
  apply (row_or_col hT j).resolve_left
  rintro ⟨p, hp, g, hg⟩; obtain ⟨q, hq, f, hf⟩ := hcol
  have cross : T (outer (basisVec j) (g.symm q)) = T (outer (basisVec i) (f.symm p)) := by
    rw [hg, hf, g.apply_symm_apply, f.apply_symm_apply]
  exact hq (by simpa using congrArg g (separate T he cross))

private theorem scalar_equivs (f g : V n ≃ₗ[ℂ] V n) (h : ∀ v, ∃ c : ℂ, g v = c • f v) :
    ∃ c : ℂ, ∀ v, g v = c • f v := by
  let a := g.toLinearMap.comp f.symm.toLinearMap
  have hi (v : V n) : ¬ LinearIndependent ℂ ![v, a v] := by
    obtain ⟨c,hc⟩ := h (f.symm v)
    have he : a v = c • v := by simpa [a] using hc
    rw [linearIndependent_fin2]; intro ⟨hne, hind⟩
    change a v ≠ 0 at hne
    by_cases hz : c = 0
    · exact hne (by simp [he,hz])
    · apply hind c⁻¹; change c⁻¹ • a v = v; simp [he, smul_smul, hz]
  obtain ⟨c,hc⟩ := a.exists_eq_smul_id_of_forall_notLinearIndependent hi
  refine ⟨c, fun v ↦ ?_⟩
  have eq := LinearMap.congr_fun hc (f v)
  simpa [a] using eq

private theorem row_product {T : E n} (hT : Pres T) (i₀ : Fin n) (hall : ∀ i, RowForm T i) :
    ∃ P Q : M n, ∀ X, T X = P * X * Q := by
  classical
  choose p hp f hf using hall
  have compare (i) : ∃ c : ℂ, ∀ v, f i v = c • f i₀ v := by
    by_cases he : i = i₀
    · exact ⟨1, fun v ↦ by simp [he]⟩
    have independent : ¬ ∃ c : ℂ, p i = c • p i₀ := by
      rintro ⟨c, hc⟩
      let v := basisVec i
      have cross : T (outer (basisVec i) ((f i).symm v)) =
          T (outer (basisVec i₀) ((f i₀).symm (c • v))) := by
        rw [hf, hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hc]
        simp only [outer, smul_vecMulVec, vecMulVec_smul]
      exact basisVec_ne i (by simpa [v] using congrArg (f i) (separate T he cross))
    apply scalar_equivs; intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    have hs := low_image hT (basisVec i₀ + basisVec i) v
    rw [show outer (basisVec i₀ + basisVec i) v = outer (basisVec i₀) v + outer (basisVec i) v
      from add_vecMulVec _ _ _, map_add, hf, hf] at hs
    exact (align (hp i₀) (fun h ↦ hv ((f i₀).map_eq_zero_iff.mp h)) _ _ hs).resolve_left independent
  choose c hc using compare
  let P : M n := of fun k i ↦ c i * p i k
  let Q : M n := (LinearMap.toMatrix' (f i₀).toLinearMap)ᵀ
  refine ⟨P, Q, fun X ↦ ?_⟩
  have cols (i) : P *ᵥ basisVec i = c i • p i := by
    funext k; simp [mulVec, dotProduct, basisVec, Pi.single_apply, P]
  have roweq (i) (v : V n) : T (outer (basisVec i) v) = P * outer (basisVec i) v * Q := by
    rw [hf, hc, mul_vecMulVec, vecMulVec_mul, cols]
    simp [outer, Q, vecMul_transpose]
  have rowsum : ∑ i, outer (basisVec i) (X i) = X := by
    apply Matrix.ext; intro k l
    simp [Matrix.sum_apply, vecMulVec_apply, basisVec, Pi.single_apply]
  calc T X = ∑ i, T (outer (basisVec i) (X i)) := by rw [← map_sum, rowsum]
       _ = ∑ i, P * outer (basisVec i) (X i) * Q := Finset.sum_congr rfl fun i _ ↦ roweq i _
       _ = P * X * Q := by rw [← Finset.sum_mul, ← Finset.mul_sum, rowsum]

private theorem unit_factors {T : E n} {P Q : M n} (h : ∀ X, T X = P * X * Q) :
    IsUnit P ∧ IsUnit Q := by
  obtain ⟨Y,hY⟩ := T.surjective 1
  have hu : IsUnit (P * Y * Q) := (h Y ▸ hY) ▸ isUnit_one
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu), isUnit_of_mul_isUnit_right hu⟩

/-- **Marcus–Moyls rank-one preserver theorem.** Let $n\ge 2$ and let $T$ be a complex-linear
bijection of the space of complex $n\times n$ matrices. It takes each matrix of rank one to a
matrix of rank one if and only if there are fixed invertible matrices $P,Q$ such that either
$T(X)=PXQ$ for every $X$ or $T(X)=PX^{\mathsf T}Q$ for every $X$. The transpose is the ordinary
transpose, without conjugating entries.

Source: M. Marcus and B. N. Moyls, *Transformations on tensor product spaces*, Pacific J. Math.
9 (1959), no. 4, 1215–1221, DOI 10.2140/pjm.1959.9.1215,
[Corollary, p. 1219](https://msp.org/pjm/1959/9-4/pjm-v9-n4-p17-p.pdf#page=6)
to Theorem 1, p. 1218. The field in §1, p. 1215 is algebraically closed of characteristic zero;
the corollary does not require bijectivity. Here the field is specialized to $\mathbb C$ and
bijectivity is assumed. The corollary gives the forward implication; the converse is derived
here. -/
theorem preserves_rank_one_iff_mul_or_transpose (hn : 2 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (∀ X, X.rank = 1 → (T X).rank = 1) ↔
      ∃ P Q : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ IsUnit Q ∧
        ((∀ X, T X = P * X * Q) ∨ (∀ X, T X = P * Xᵀ * Q)) := by
  constructor
  · intro hT
    let i₀ : Fin n := ⟨0, by omega⟩
    rcases orientations hT with hrow | hcol
    · obtain ⟨P,Q,h⟩ := row_product hT i₀ hrow
      exact ⟨P,Q,(unit_factors h).1,(unit_factors h).2,Or.inl h⟩
    · let S := T.trans (transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ)
      have hS : Pres S := fun X hX ↦ by simpa [S] using hT X hX
      have hall (i) : RowForm S i := by
        obtain ⟨p,hp,f,h⟩ := hcol i
        exact ⟨p,hp,f,fun v ↦ by simp [S, h v, outer]⟩
      obtain ⟨P,Q,h⟩ := row_product hS i₀ hall
      obtain ⟨hP,hQ⟩ := unit_factors h
      refine ⟨Qᵀ, Pᵀ, (isUnit_transpose Q).mpr hQ, (isUnit_transpose P).mpr hP, Or.inr fun X ↦ ?_⟩
      simpa [S, transpose_mul, Matrix.mul_assoc] using congrArg transpose (h X)
  · rintro ⟨P,Q,hP,hQ,h | h⟩ X hX <;> rw [h X, rank_mul_eq_left_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp hQ), rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp hP)] <;> simpa only [rank_transpose] using hX

end Matrix
