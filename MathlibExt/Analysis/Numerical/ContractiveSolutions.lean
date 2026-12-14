/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.Numerical.DissipativeSystem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.InnerProductSpace.CompactSpectral

/-!
# Contractive solutions of ordinary differential equations

Two solutions are contractive when their distance does not increase on the time
half-line. To estimate the distance between solutions of a linear system, one can
instead estimate the derivative of the squared distance after removing an exponential
factor. Solutions of a dissipative system are contractive, since the squared distance
does not increase.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations* (§5, inequality (91)
  and Definition 14, p. 59; the computation leading to (92), p. 59; Definition 15,
  p. 60)][suli2022nsodes]. The printed left-hand side of Definition 14 is `‖u(x₂) − v(x₁)‖`;
  the intended distance, used here, is `‖u(x₂) − v(x₂)‖`. The spectral estimate (91) in the
  Euclidean norm needs more than negative eigenvalue real parts; here it is proved for
  normal matrices.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MathlibExt.Analysis.Numerical

/-- **Contractive solutions.** Two paths are contractive on the closed time half-line
`[t₀, ∞)` if the distance at `t₂` is at most the distance at `t₁` whenever `t₀ ≤ t₁ ≤ t₂`.
The distance is the norm of their difference in a normed additive group; the Euclidean
case uses the Euclidean norm. A differential equation, if any, is a separate hypothesis. -/
def AreContractive {E : Type*} [NormedAddCommGroup E] (t₀ : ℝ) (u v : ℝ → E) : Prop :=
  AntitoneOn (fun t ↦ ‖u t - v t‖) (Ici t₀)

private theorem norm_le_exp_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t₀ t₁ t₂ β : ℝ} {w F : ℝ → E}
    (hw : ∀ t ∈ Ici t₀, HasDerivWithinAt w (F t) (Ici t₀) t)
    (hF : ∀ t ∈ Ici t₀, ⟪w t, F t⟫_ℝ ≤ β * ‖w t‖ ^ 2)
    (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    ‖w t₂‖ ≤ Real.exp ((t₂ - t₁) * β) * ‖w t₁‖ := by
  let weight : ℝ → ℝ := fun t ↦ Real.exp (-2 * β * (t - t₁))
  let energy : ℝ → ℝ := fun t ↦ weight t * ‖w t‖ ^ 2
  let rate : ℝ → ℝ := fun t ↦ weight t * (2 * ⟪w t, F t⟫_ℝ - 2 * β * ‖w t‖ ^ 2)
  have hdWeight (t : ℝ) : HasDerivAt weight ((-2 * β) * weight t) t := by
    have hd := (Real.hasDerivAt_exp (-2 * β * (t - t₁))).comp t
      (((hasDerivAt_id t).sub_const t₁).const_mul (-2 * β))
    simpa [weight, Function.comp_def, mul_comm] using hd
  have hdEnergy (t : ℝ) (ht : t ∈ Ici t₀) :
      HasDerivWithinAt energy (rate t) (Ici t₀) t := by
    convert ((hdWeight t).hasDerivWithinAt.mul (hw t ht).norm_sq) using 1
    dsimp [rate]
    ring
  have hm : AntitoneOn energy (Ici t₀) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    · exact fun t ht ↦ (hdEnergy t ht).continuousWithinAt
    · exact fun t ht ↦ (hdEnergy t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (by linarith [hF t (interior_subset ht)])
  have hWeight₁ : weight t₁ = 1 := by simp [weight]
  have hWeight₂ : weight t₂ * Real.exp ((t₂ - t₁) * β) ^ 2 = 1 := by
    change Real.exp (-2 * β * (t₂ - t₁)) * Real.exp ((t₂ - t₁) * β) ^ 2 = 1
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    rw [show -2 * β * (t₂ - t₁) + ((t₂ - t₁) * β + (t₂ - t₁) * β) = 0 by ring,
      Real.exp_zero]
  have h := hm h₀₁ (h₀₁.trans h₁₂) h₁₂
  change weight t₂ * ‖w t₂‖ ^ 2 ≤ weight t₁ * ‖w t₁‖ ^ 2 at h
  rw [hWeight₁, one_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp ((t₂ - t₁) * β)))
  rw [← mul_assoc, mul_comm (Real.exp _ ^ 2) (weight t₂), hWeight₂, one_mul, ← mul_pow] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp hh

private theorem re_inner_apply_le_of_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [LocallyCompactSpace E]
    [FiniteDimensional ℂ E] {T : E →L[ℂ] E} {β : ℝ}
    (hT : IsStarNormal T)
    (hβ : ∀ μ, Module.End.HasEigenvalue T.toLinearMap μ → μ.re ≤ β) (x : E) :
    (⟪x, T x⟫_ℂ).re ≤ β * ‖x‖ ^ 2 := by
  classical
  obtain ⟨ι, b, μ, -, hb⟩ :=
    MathlibExt.Analysis.InnerProductSpace.CompactSpectralWanted.compactNormal_hilbertBasis T
      (isCompactOperator_of_locallyCompactSpace_dom T) hT
  let : Finite ι := b.orthonormal.linearIndependent.finite
  let : Fintype ι := Fintype.ofFinite ι
  let e := b.toOrthonormalBasis
  have he (i : ι) : T (e i) = μ i • e i := by simpa [e] using hb i
  have hμ (i : ι) : (μ i).re ≤ β := by
    apply hβ
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (he i), e.orthonormal.ne_zero i⟩)
  let a := e.repr x
  let c : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ μ i * a i)
  have hxT : T x = e.repr.symm c := calc
    T x = T (∑ i, a i • e i) := congrArg T (e.sum_repr x).symm
    _ = ∑ i, a i • (μ i • e i) := by simp only [map_sum, map_smul, he]
    _ = e.repr.symm c := by
      rw [← e.sum_repr_symm c]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm]
  have hself : ∑ i, ‖a i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  calc
    (⟪x, T x⟫_ℂ).re = (⟪a, c⟫_ℂ).re := by
      rw [hxT, ← e.repr.inner_map_map]
      simp only [LinearIsometryEquiv.apply_symm_apply, a]
    _ = ∑ i, (μ i).re * ‖a i‖ ^ 2 := by
      rw [PiLp.inner_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (⟪a i, μ i • a i⟫_ℂ).re = _
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [Complex.mul_re, ← Complex.ofReal_pow]
    _ ≤ ∑ i, β * ‖a i‖ ^ 2 := Finset.sum_le_sum (fun i _ ↦
      mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _))
    _ = β * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, hself]

private noncomputable def complexCoordinates {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 ((algebraMap ℝ ℂ) ∘ WithLp.ofLp v)

private theorem complexCoordinates_inner {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) :
    (⟪complexCoordinates v, complexCoordinates w⟫_ℂ).re = ⟪v, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [complexCoordinates, RCLike.inner_apply, mul_comm]

private theorem inner_apply_le_of_normal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {β : ℝ}
    (hA : IsStarNormal A)
    (hβ : ∀ μ, Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toEuclideanLin μ → μ.re ≤ β)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A x⟫_ℝ ≤ β * ‖x‖ ^ 2 := by
  let B := A.map (algebraMap ℝ ℂ)
  have hstar : (star A).map (algebraMap ℝ ℂ) = star B := by
    ext i j
    simp [B, Matrix.star_eq_conjTranspose]
  let : IsStarNormal B := ⟨by
    change star B * B = B * star B
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hA.star_comm_self.eq
    simpa only [Matrix.map_mul, hstar] using h⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m) B
  have hT : IsStarNormal T :=
    IsStarNormal.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m)) B
  have hTβ (μ : ℂ) (hμ : Module.End.HasEigenvalue T.toLinearMap μ) : μ.re ≤ β :=
    hβ μ (by simpa only [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hμ)
  let U := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A
  have hcoord : T (complexCoordinates x) = complexCoordinates (U x) := by
    ext i
    exact (RingHom.map_mulVec (algebraMap ℝ ℂ) A (WithLp.ofLp x) i).symm
  have hnorm : ‖complexCoordinates x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc
      _ = (⟪complexCoordinates x, complexCoordinates x⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (complexCoordinates x)).symm
      _ = _ := by rw [complexCoordinates_inner, real_inner_self_eq_norm_sq]
  calc
    ⟪x, U x⟫_ℝ = (⟪complexCoordinates x, T (complexCoordinates x)⟫_ℂ).re := by
      rw [hcoord, complexCoordinates_inner]
    _ ≤ β * ‖complexCoordinates x‖ ^ 2 := re_inner_apply_le_of_normal hT hTβ _
    _ = β * ‖x‖ ^ 2 := by rw [hnorm]

/-- **Spectral separation bound for a normal linear ODE.** Let `u` and `v` solve `y' = Ay`
on the closed half-line `[t₀, ∞)` in the within-derivative sense, for a real normal matrix `A`.
For all `t₀ ≤ t₁ ≤ t₂`, their distance at `t₂` is at most `exp ((t₂ - t₁) * β)` times
that at `t₁`, where `β` is any upper bound on the real parts of the eigenvalues of the
complexification of `A`. -/
theorem norm_sub_le_exp_of_isStarNormal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {t₀ t₁ t₂ β : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hA : IsStarNormal A)
    (hβ : ∀ μ, Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toEuclideanLin μ → μ.re ≤ β)
    (hu : ∀ t ∈ Ici t₀,
      HasDerivWithinAt u (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A (u t)) (Ici t₀) t)
    (hv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A (v t)) (Ici t₀) t)
    (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    ‖u t₂ - v t₂‖ ≤ Real.exp ((t₂ - t₁) * β) * ‖u t₁ - v t₁‖ := by
  apply norm_le_exp_of_inner_le (w := u - v)
      (F := fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A (u t - v t)) _ _ h₀₁ h₁₂
  · intro t ht
    rw [map_sub]
    exact (hu t ht).sub (hv t ht)
  · exact fun t _ ↦ inner_apply_le_of_normal hA hβ (u t - v t)

/-- **Contractivity for a normal linear ODE.** Suppose `A` is a real normal matrix and all
its complex eigenvalues have nonpositive real parts. Any two solutions of `y' = Ay` on
`[t₀, ∞)`, in the within-derivative sense on the closed half-line, are contractive there
in the Euclidean norm. In particular, strictly negative real parts suffice. -/
theorem areContractive_of_isStarNormal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {t₀ : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hA : IsStarNormal A)
    (hARe : ∀ μ, Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toEuclideanLin μ → μ.re ≤ 0)
    (hu : ∀ t ∈ Ici t₀,
      HasDerivWithinAt u (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A (u t)) (Ici t₀) t)
    (hv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A (v t)) (Ici t₀) t) :
    AreContractive t₀ u v := by
  intro t₁ h₁ t₂ _ h₁₂
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    norm_sub_le_exp_of_isStarNormal hA hARe hu hv h₁ h₁₂

/-- **Solutions of a dissipative system are contractive.** Let
$f : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ be the vector field of the system
$y' = f(x, y)$, dissipative on $[x_0, \infty)$: $\langle f(x, u) - f(x, v), u - v \rangle \le 0$
for every $x \ge x_0$ and all $u, v \in \mathbb{R}^m$, with the Euclidean inner product. Let
$u$ and $v$ be solutions of $y' = f(x, y)$ on $[x_0, \infty)$: at every $x \ge x_0$ they have
derivatives $f(x, u(x))$ and $f(x, v(x))$ within $[x_0, \infty)$. Then $u$ and $v$ are
contractive on $[x_0, \infty)$ in the Euclidean norm: $\|u(x_2) - v(x_2)\| \le
\|u(x_1) - v(x_1)\|$ whenever $x_0 \le x_1 \le x_2$.

Source: [E. Süli, *Numerical Solution of Ordinary Differential Equations* (§5, the
computation leading to (92), p. 59, and the conclusion after Definition 15,
p. 60)][suli2022nsodes]. -/
theorem areContractive_of_isDissipativeSystem {m : ℕ} {x₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u v : ℝ → EuclideanSpace ℝ (Fin m)} (hf : IsDissipativeSystem x₀ f)
    (hu : ∀ x ∈ Ici x₀, HasDerivWithinAt u (f x (u x)) (Ici x₀) x)
    (hv : ∀ x ∈ Ici x₀, HasDerivWithinAt v (f x (v x)) (Ici x₀) x) :
    AreContractive x₀ u v := by
  intro x₁ h₁ x₂ _ h₁₂
  have h := norm_le_exp_of_inner_le (w := u - v) (F := fun x ↦ f x (u x) - f x (v x)) (β := 0)
    (fun x hx ↦ (hu x hx).sub (hv x hx))
    (fun x hx ↦ by
      rw [zero_mul, real_inner_comm]
      exact hf x hx (u x) (v x)) h₁ h₁₂
  simpa only [mul_zero, Real.exp_zero, one_mul, Pi.sub_apply] using h

end MathlibExt.Analysis.Numerical
