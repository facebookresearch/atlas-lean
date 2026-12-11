/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathlibExt.Analysis.Convex.ConicDuality


/-!
# Semidefinite programming duality

`MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality`
states weak duality, attainment under either Slater condition with a real optimal value,
and complementary slackness. The proof represents symmetric matrices as a Euclidean subspace
and applies conic duality to their self-dual positive semidefinite cone.

## Main results

* `MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality`.

Sources: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38(1)
(1996), 49–95 (§3.1), https://doi.org/10.1137/1038003; S. Boyd and L. Vandenberghe,
Convex Optimization, Cambridge University Press, 2004, §5.9,
https://web.stanford.edu/~boyd/cvxbook/; B. Gärtner and J. Matoušek, Approximation
Algorithms and Semidefinite Programming, Springer, 2012, Ch. 4 (§4.2),
https://doi.org/10.1007/978-3-642-22015-9.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SemidefiniteDualityWanted

open Matrix Set
open scoped InnerProductSpace

private theorem trace_nonneg (n : ℕ) (S X : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (S * X).trace := by
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  simp only [star_trivial, Matrix.mul_sum, trace_sum, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]
  exact Finset.sum_nonneg fun i _ => by simpa using hS.dotProduct_mulVec_nonneg (v i)
private theorem trace_zero (n : ℕ) (S X : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hX : X.PosSemidef) :
    (S * X).trace = 0 ↔ X * S = 0 := by
  constructor
  · intro h
    obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
    have hs : ∀ i, S *ᵥ v i = 0 := by
      rw [hv] at h
      simp only [star_trivial, Matrix.mul_sum, trace_sum, mul_vecMulVec, trace_vecMulVec,
        dotProduct_comm] at h
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => by simpa using hS.dotProduct_mulVec_nonneg (v i))).mp h
      intro i
      exact hS.dotProduct_mulVec_zero_iff.mp (by simpa using hh i (Finset.mem_univ i))
    have hx : S * X = 0 := by
      rw [hv]
      simp only [star_trivial, Matrix.mul_sum, mul_vecMulVec, hs, zero_vecMulVec,
        Finset.sum_const_zero]
    have ht := congrArg Matrix.transpose hx
    simpa only [transpose_mul, hS.isHermitian.isSymm.eq, hX.isHermitian.isSymm.eq,
      transpose_zero] using ht
  · intro h
    rw [Matrix.trace_mul_comm, h, Matrix.trace_zero]

private def vecMatrix (n : ℕ) : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ]
    Matrix (Fin n) (Fin n) ℝ where
  toFun X i j := X (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def symSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  carrier := {X | (vecMatrix n X).IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hx hy := hx.add hy
  smul_mem' r _ hx := hx.smul r
private abbrev SymMat (n : ℕ) := symSubmodule n
private instance symCoe (n : ℕ) : Coe (SymMat n) (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun X => vecMatrix n X.val⟩
private def symOf (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) : SymMat n :=
  ⟨WithLp.toLp 2 (fun ij => X ij.1 ij.2), hX⟩
@[simp] private theorem symOf_coe (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsSymm) : (symOf n X hX : Matrix (Fin n) (Fin n) ℝ) = X := rfl
private theorem sym_hermitian (n : ℕ) (X : SymMat n) :
    (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr X.property
private theorem sym_inner (n : ℕ) (X Y : SymMat n) :
    ⟪X, Y⟫_ℝ = ((Y : Matrix (Fin n) (Fin n) ℝ) * X).trace := by
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change Y.val (i, j) * X.val (i, j) = Y.val (i, j) * X.val (j, i)
  rw [show X.val (i, j) = X.val (j, i) from X.property.apply j i]
private noncomputable def psdCone (n : ℕ) : ProperCone ℝ (SymMat n) :=
  ProperCone.innerDual {X | ∃ v : Fin n → ℝ,
    (X : Matrix (Fin n) (Fin n) ℝ) = vecMulVec v v}
private theorem mem_psdCone (n : ℕ) (S : SymMat n) :
    S ∈ psdCone n ↔ (S : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  rw [psdCone, ProperCone.mem_innerDual]
  constructor
  · intro h
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨sym_hermitian n S, fun v => ?_⟩
    let X : SymMat n := symOf n (vecMulVec v v)
      (by simpa using (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSymm)
    have hh := h (x := X) ⟨v, rfl⟩
    rw [sym_inner] at hh
    simpa only [X, symOf_coe, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
      star_trivial] using hh
  · intro h X hx
    obtain ⟨v, hv⟩ := hx
    rw [sym_inner, hv]
    simpa [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      using h.dotProduct_mulVec_nonneg v
private theorem psd_selfdual (n : ℕ) :
    ProperCone.innerDual (psdCone n : Set (SymMat n)) = psdCone n := by
  ext S
  rw [ProperCone.mem_innerDual, mem_psdCone]
  constructor
  · intro h
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨sym_hermitian n S, fun v => ?_⟩
    let X : SymMat n := symOf n (vecMulVec v v)
      (by simpa using (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSymm)
    have hx : X ∈ psdCone n := by
      rw [mem_psdCone]
      simpa only [X, symOf_coe, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    have hh := h hx
    rw [sym_inner] at hh
    simpa only [X, symOf_coe, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
      star_trivial] using hh
  · intro h X hx
    rw [sym_inner]
    exact trace_nonneg n _ _ h ((mem_psdCone n X).mp hx)
private theorem psd_interior (n : ℕ) (S : SymMat n)
    (hS : (S : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    S ∈ interior (psdCone n : Set (SymMat n)) := by
  let q : SymMat n → (Fin n → ℝ) → ℝ := fun X v => v ⬝ᵥ ((X : Matrix _ _ ℝ) *ᵥ v)
  have hq : Continuous (fun p : SymMat n × (Fin n → ℝ) => q p.1 p.2) := by
    apply Continuous.dotProduct continuous_snd
    exact ((vecMatrix n).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_fst)).matrix_mulVec continuous_snd
  have he : ∀ᶠ X in nhds S, ∀ v ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < q X v := by
    apply (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    intro v hv
    apply (isOpen_lt continuous_const hq).mem_nhds
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    simpa [q] using hS.dotProduct_mulVec_pos hv0
  rw [mem_interior_iff_mem_nhds]
  apply he.mono
  intro X hX
  change X ∈ psdCone n
  rw [mem_psdCone]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sym_hermitian n X)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have hh := (hX _ hs).le
  have heq : q X (‖v‖⁻¹ • v) = (‖v‖⁻¹ * ‖v‖⁻¹) * q X v := by
    simp [q, mulVec_smul, dotProduct_smul, smul_dotProduct, mul_assoc]
  rw [heq] at hh
  have hvq : 0 ≤ q X v := nonneg_of_mul_nonneg_right hh (mul_pos (inv_pos.mpr hn) (inv_pos.mpr hn))
  simpa [q] using hvq

@[simp] private theorem sym_sub_coe (n : ℕ) (X Y : SymMat n) :
    ((X - Y : SymMat n) : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) - Y := rfl
@[simp] private theorem sym_smul_coe (n : ℕ) (r : ℝ) (X : SymMat n) :
    ((r • X : SymMat n) : Matrix (Fin n) (Fin n) ℝ) =
      r • (X : Matrix (Fin n) (Fin n) ℝ) := rfl
@[simp] private theorem sym_sum_coe (n m : ℕ) (X : Fin m → SymMat n) :
    ((∑ i, X i : SymMat n) : Matrix (Fin n) (Fin n) ℝ) = ∑ i, (X i : Matrix _ _ ℝ) :=
  map_sum ((vecMatrix n).comp (symSubmodule n).subtype) X Finset.univ
private noncomputable def constraintMap (n m : ℕ) (A : Fin m → SymMat n) :
    SymMat n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun X := WithLp.toLp 2 (fun i => ⟪A i, X⟫_ℝ)
  map_add' X Y := by ext i; simp [inner_add_right]
  map_smul' r X := by ext i; simp [real_inner_smul_right]
@[simp] private theorem constraintMap_apply (n m : ℕ) (A : Fin m → SymMat n)
    (X : SymMat n) (i : Fin m) : constraintMap n m A X i = ⟪A i, X⟫_ℝ := rfl
private theorem constraintMap_adjoint (n m : ℕ) (A : Fin m → SymMat n)
    (y : EuclideanSpace ℝ (Fin m)) :
    (constraintMap n m A).adjoint y = ∑ i, y i • A i := by
  apply ext_inner_left ℝ
  intro X
  rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, inner_sum, real_inner_smul_right, real_inner_comm]

private theorem max_multiplier (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F) (b : F) (c : E) (v : ℝ)
    (hv : IsLUB ((fun x : E => ⟪c, x⟫_ℝ) '' {x | x ∈ K ∧ A x = b}) v)
    (hstrict : ∃ x ∈ interior (K : Set E), A x = b) :
    ∃ y : F, A.adjoint y - c ∈ ProperCone.innerDual (K : Set E) ∧ ⟪b, y⟫_ℝ = v := by
  have hglb : IsGLB ((fun x : E => ⟪-c, x⟫_ℝ) '' {x | x ∈ K ∧ A x = b}) (-v) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [inner_neg_left] using neg_le_neg (hv.1 ⟨x, hx, rfl⟩)
    · intro z hz
      have hz' : v ≤ -z := hv.2 (by
        rintro _ ⟨x, hx, rfl⟩
        have hh := hz ⟨x, hx, rfl⟩
        simp only [inner_neg_left] at hh
        linarith)
      linarith
  obtain ⟨⟨y, hy, hval⟩, _⟩ :=
    (MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality K A b (-c)).2
      (-v) hglb hstrict
  refine ⟨-y, ?_, ?_⟩
  · have heq : A.adjoint (-y) - c = -c - A.adjoint y := by
      rw [map_neg]
      abel
    rwa [heq]
  · simpa only [inner_neg_right, neg_neg] using congrArg Neg.neg hval
private theorem dual_multiplier (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F) (b : F) (c : E) (v : ℝ)
    (hv : IsGLB ((fun y : F => ⟪b, y⟫_ℝ) '' {y | A.adjoint y - c ∈ K}) v)
    (hstrict : ∃ y : F, A.adjoint y - c ∈ interior (K : Set E)) :
    ∃ x : E, x ∈ ProperCone.innerDual (K : Set E) ∧ A x = b ∧ ⟪c, x⟫_ℝ = v := by
  let P : ProperCone ℝ (WithLp 2 (E × F)) := K.comap (WithLp.fstL 2 ℝ E F)
  let L : WithLp 2 (E × F) →ₗ[ℝ] E :=
    (WithLp.fstL 2 ℝ E F).toLinearMap -
      A.adjoint.comp (WithLp.sndL 2 ℝ E F).toLinearMap
  let cost : WithLp 2 (E × F) := WithLp.toLp 2 (0, b)
  have hL (p : WithLp 2 (E × F)) : L p = p.fst - A.adjoint p.snd := rfl
  have hcost (p : WithLp 2 (E × F)) : ⟪cost, p⟫_ℝ = ⟪b, p.snd⟫_ℝ := by
    simp [cost, WithLp.prod_inner_apply]
  have hglb : IsGLB ((fun p : WithLp 2 (E × F) => ⟪cost, p⟫_ℝ) ''
      {p | p ∈ P ∧ L p = -c}) v := by
    have heq : ((fun p : WithLp 2 (E × F) => ⟪cost, p⟫_ℝ) '' {p | p ∈ P ∧ L p = -c}) =
        ((fun y : F => ⟪b, y⟫_ℝ) '' {y | A.adjoint y - c ∈ K}) := by
      ext t
      constructor
      · rintro ⟨p, ⟨hs, he⟩, rfl⟩
        have hsy : p.fst = A.adjoint p.snd - c := by
          rw [hL] at he
          have ht := congrArg (fun x => x + A.adjoint p.snd) he
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using ht
        refine ⟨p.snd, ?_, (hcost p).symm⟩
        change p.fst ∈ K at hs
        change A.adjoint p.snd - c ∈ K
        rwa [← hsy]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨WithLp.toLp 2 (A.adjoint y - c, y), ⟨hy, ?_⟩, hcost _⟩
        simp [hL]
    rwa [heq]
  have hstr : ∃ p ∈ interior (P : Set (WithLp 2 (E × F))), L p = -c := by
    obtain ⟨y, hy⟩ := hstrict
    refine ⟨WithLp.toLp 2 (A.adjoint y - c, y), ?_, by simp [hL]⟩
    have ho : IsOpen ((WithLp.fstL 2 ℝ E F) ⁻¹' interior (K : Set E)) :=
      isOpen_interior.preimage (WithLp.fstL 2 ℝ E F).continuous
    have hsub : (WithLp.fstL 2 ℝ E F) ⁻¹' interior (K : Set E) ⊆
        (P : Set (WithLp 2 (E × F))) := by
      intro p hp
      change p.fst ∈ K
      exact interior_subset hp
    apply interior_mono hsub
    rwa [ho.interior_eq]
  obtain ⟨⟨z, hz, hval⟩, _⟩ :=
    (MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality P L (-c) cost).2
      v hglb hstr
  have hadj : L.adjoint z = WithLp.toLp 2 (z, -A z) := by
    apply ext_inner_right ℝ
    intro p
    rw [L.adjoint_inner_left, hL, WithLp.prod_inner_apply]
    change ⟪z, p.fst - A.adjoint p.snd⟫_ℝ = ⟪z, p.fst⟫_ℝ + ⟪-A z, p.snd⟫_ℝ
    rw [inner_sub_right, inner_neg_left, A.adjoint_inner_right]
    rfl
  have hdual := ProperCone.mem_innerDual.mp hz
  have hx : -z ∈ ProperCone.innerDual (K : Set E) := by
    rw [ProperCone.mem_innerDual]
    intro s hs
    have hh := hdual (x := WithLp.toLp 2 (s, 0)) hs
    change 0 ≤ ⟪WithLp.toLp 2 (s, 0), cost - L.adjoint z⟫_ℝ at hh
    rw [hadj] at hh
    simpa [cost, WithLp.prod_inner_apply] using hh
  have hAb : b + A z = 0 := by
    have hh := hdual (x := WithLp.toLp 2 (0, -(b + A z))) K.zero_mem
    change 0 ≤ ⟪WithLp.toLp 2 (0, -(b + A z)), cost - L.adjoint z⟫_ℝ at hh
    rw [hadj] at hh
    have hh' : 0 ≤ ⟪-A z + -b, b + A z⟫_ℝ := by
      simpa [cost, WithLp.prod_inner_apply] using hh
    rw [show -A z + -b = -(b + A z) by abel, inner_neg_left] at hh'
    exact real_inner_self_nonpos.mp (neg_nonneg.mp hh')
  refine ⟨-z, hx, ?_, ?_⟩
  · rw [map_neg]
    rw [eq_neg_of_add_eq_zero_right hAb, neg_neg]
  · simpa only [inner_neg_left, inner_neg_right] using hval

/-- **Semidefinite programming duality under Slater's condition.** Let C, A₁, …, Aₘ
be real symmetric n × n matrices (n ≥ 1) and b ∈ ℝᵐ. For the primal program
p⋆ = sup{tr(CX) : tr(AᵢX) = bᵢ, X ⪰ 0} and the dual program
d⋆ = inf{bᵀy : S(y) := Σᵢ yᵢAᵢ − C ⪰ 0}: weak duality holds pointwise, with the gap
bᵀy − tr(CX) equal to tr(S(y)X) ≥ 0, hence p⋆ ≤ d⋆ unconditionally in EReal
(the EReal sSup of the primal values is at most the EReal sInf of the dual values,
covering infeasible and unbounded programs); if p⋆ is finite with real least upper bound p
and a strictly feasible X₀ ≻ 0 exists then p is the least dual value (IsLeast), i.e. p⋆ = d⋆
with the dual infimum attained, and dually if d⋆ is finite with real greatest lower bound d
and some y₀ has S(y₀) ≻ 0 then d is the greatest primal value (IsGreatest), i.e. p⋆ = d⋆
with the primal supremum attained; feasible X, (y, S) have tr(CX) = bᵀy iff tr(SX) = 0, iff
XS = 0.

Sources: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38(1)
(1996), 49–95 (§3.1), https://doi.org/10.1137/1038003; S. Boyd and L. Vandenberghe,
Convex Optimization, Cambridge University Press, 2004, §5.9,
https://web.stanford.edu/~boyd/cvxbook/; B. Gärtner and J. Matoušek, Approximation
Algorithms and Semidefinite Programming, Springer, 2012, Ch. 4 (§4.2),
https://doi.org/10.1007/978-3-642-22015-9. -/
public theorem semidefinite_weak_and_strong_duality
    (n m : ℕ) (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (hC : C.IsSymm) (hA : ∀ i, (A i).IsSymm) :
    let slack : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => (∑ i, y i • A i) - C
    let primal : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {X | X.PosSemidef ∧ ∀ i, ((A i * X).trace) = b i}
    let dual : Set (Fin m → ℝ) := {y | (slack y).PosSemidef}
    let primalObj : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => (C * X).trace
    let dualObj : (Fin m → ℝ) → ℝ := fun y => ∑ i, b i * y i
    (∀ X ∈ primal, ∀ y ∈ dual,
      dualObj y - primalObj X = ((slack y * X).trace) ∧ 0 ≤ ((slack y * X).trace)) ∧
    (sSup (((↑) : ℝ → EReal) '' (primalObj '' primal)) ≤ sInf (((↑) : ℝ →
      EReal) '' (dualObj '' dual))) ∧
    (∀ p : ℝ, IsLUB (primalObj '' primal) p →
      (∃ X₀, X₀.PosDef ∧ ∀ i, ((A i * X₀).trace) = b i) →
      IsLeast (dualObj '' dual) p) ∧
    (∀ d : ℝ, IsGLB (dualObj '' dual) d →
      (∃ y₀, (slack y₀).PosDef) →
      IsGreatest (primalObj '' primal) d) ∧
    (∀ X ∈ primal, ∀ y ∈ dual,
      (primalObj X = dualObj y ↔ ((slack y * X).trace) = 0) ∧
      (((slack y * X).trace) = 0 ↔ X * slack y = 0))
    := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  let n := k + 1
  dsimp only
  let K := psdCone n
  let c := symOf n C hC
  let a : Fin m → SymMat n := fun i => symOf n (A i) (hA i)
  let L := constraintMap n m a
  let beta : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  have hc (X : SymMat n) : ⟪c, X⟫_ℝ = (C * (X : Matrix _ _ ℝ)).trace := by
    rw [sym_inner, Matrix.trace_mul_comm]
    rfl
  have hL (X : SymMat n) (i : Fin m) : L X i = (A i * (X : Matrix _ _ ℝ)).trace := by
    rw [constraintMap_apply, sym_inner, Matrix.trace_mul_comm]
    rfl
  have hb (y : EuclideanSpace ℝ (Fin m)) : ⟪beta, y⟫_ℝ = ∑ i, b i * y i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [beta, dotProduct, mul_comm]
  have hadj (y : EuclideanSpace ℝ (Fin m)) :
      ((L.adjoint y - c : SymMat n) : Matrix (Fin n) (Fin n) ℝ) =
        (∑ i, y i • A i) - C := by
    rw [sym_sub_coe, constraintMap_adjoint, sym_sum_coe]
    simp only [sym_smul_coe, a, c, symOf_coe]
  have hweak : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (X.PosSemidef ∧ ∀ i, (A i * X).trace = b i) → ∀ y : Fin m → ℝ,
      (((∑ i, y i • A i) - C).PosSemidef) →
      (∑ i, b i * y i) - (C * X).trace = (((∑ i, y i • A i) - C) * X).trace ∧
      0 ≤ (((∑ i, y i • A i) - C) * X).trace := by
    intro X hX y hy
    refine ⟨?_, trace_nonneg n _ _ hy hX.1⟩
    simp only [Matrix.sub_mul, trace_sub, Matrix.sum_mul, trace_sum, Matrix.smul_mul,
      trace_smul, hX.2, smul_eq_mul, mul_comm]
  have hpimage : ((fun X : SymMat n => ⟪c, X⟫_ℝ) '' {X | X ∈ K ∧ L X = beta}) =
      ((fun X : Matrix (Fin n) (Fin n) ℝ => (C * X).trace) ''
        {X | X.PosSemidef ∧ ∀ i, (A i * X).trace = b i}) := by
    ext t
    constructor
    · rintro ⟨X, ⟨hX, he⟩, rfl⟩
      refine ⟨X, ⟨(mem_psdCone n X).mp hX, ?_⟩, (hc X).symm⟩
      intro i
      rw [← hL X i, he]
    · rintro ⟨X, ⟨hX, he⟩, rfl⟩
      let x := symOf n X hX.isHermitian.isSymm
      refine ⟨x, ⟨?_, ?_⟩, hc x⟩
      · exact (mem_psdCone n x).mpr hX
      · ext i
        rw [hL]
        exact he i
  have hdimage : ((fun y : EuclideanSpace ℝ (Fin m) => ⟪beta, y⟫_ℝ) ''
      {y | L.adjoint y - c ∈ K}) =
      ((fun y : Fin m → ℝ => ∑ i, b i * y i) ''
        {y | ((∑ i, y i • A i) - C).PosSemidef}) := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.ofLp, ?_, (hb y).symm⟩
      change ((∑ i, y i • A i) - C).PosSemidef
      rw [← hadj, ← mem_psdCone]
      exact hy
    · rintro ⟨y, hy, rfl⟩
      let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
      refine ⟨z, ?_, hb z⟩
      change L.adjoint z - c ∈ psdCone n
      rw [mem_psdCone, hadj]
      exact hy
  refine ⟨hweak, ?_, ?_, ?_, ?_⟩
  · apply sSup_le
    rintro _ ⟨r, ⟨X, hX, rfl⟩, rfl⟩
    apply le_sInf
    rintro _ ⟨s, ⟨y, hy, rfl⟩, rfl⟩
    apply EReal.coe_le_coe
    have hh := hweak X hX y hy
    linarith [hh.1, hh.2]
  · intro p hp hstrict
    have hp' : IsLUB ((fun X : SymMat n => ⟪c, X⟫_ℝ) ''
        {X | X ∈ K ∧ L X = beta}) p := by rwa [hpimage]
    have hs : ∃ X ∈ interior (K : Set (SymMat n)), L X = beta := by
      obtain ⟨X, hX, he⟩ := hstrict
      let x := symOf n X hX.isHermitian.isSymm
      refine ⟨x, psd_interior n x hX, ?_⟩
      ext i
      rw [hL]
      exact he i
    obtain ⟨y, hy, he⟩ := max_multiplier (SymMat n) (EuclideanSpace ℝ (Fin m))
      K L beta c p hp' hs
    rw [psd_selfdual] at hy
    refine ⟨?_, ?_⟩
    · rw [← hdimage]
      exact ⟨y, hy, he⟩
    · rintro _ ⟨z, hz, rfl⟩
      apply hp.2
      rintro _ ⟨X, hX, rfl⟩
      have hh := hweak X hX z hz
      linarith [hh.1, hh.2]
  · intro d hd hstrict
    have hd' : IsGLB ((fun y : EuclideanSpace ℝ (Fin m) => ⟪beta, y⟫_ℝ) ''
        {y | L.adjoint y - c ∈ K}) d := by rwa [hdimage]
    have hs : ∃ y : EuclideanSpace ℝ (Fin m),
        L.adjoint y - c ∈ interior (K : Set (SymMat n)) := by
      obtain ⟨y, hy⟩ := hstrict
      refine ⟨WithLp.toLp 2 y, psd_interior n _ ?_⟩
      rwa [hadj]
    obtain ⟨x, hx, he, hv⟩ := dual_multiplier (SymMat n) (EuclideanSpace ℝ (Fin m))
      K L beta c d hd' hs
    rw [psd_selfdual] at hx
    refine ⟨?_, ?_⟩
    · rw [← hpimage]
      exact ⟨x, ⟨hx, he⟩, hv⟩
    · rintro _ ⟨X, hX, rfl⟩
      apply hd.2
      rintro _ ⟨y, hy, rfl⟩
      have hh := hweak X hX y hy
      linarith [hh.1, hh.2]
  · intro X hX y hy
    have hh := (hweak X hX y hy).1
    refine ⟨?_, trace_zero n _ _ hy hX.1⟩
    constructor <;> intro h <;> linarith

end MathlibExt.Combinatorics.SemidefiniteDualityWanted
