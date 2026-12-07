/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The elastic Boltzmann collision operator -/

open MeasureTheory InnerProductGeometry
open scoped NNReal

namespace WantedExt.Physics

/-- Three-dimensional velocity space, with its Euclidean norm and Lebesgue measure. -/
public abbrev BoltzmannVelocity := EuclideanSpace ℝ (Fin 3)

/-- Unit scattering directions. -/
public noncomputable abbrev BoltzmannSphere := Metric.sphere (0 : BoltzmannVelocity) 1

/-- Kernels have positive relative speed and a scattering cosine in `[-1, 1]`. -/
public abbrev BoltzmannKernel :=
  Set.Ioi (0 : ℝ) × Set.Icc (-1 : ℝ) 1 → ℝ≥0

/-- The surface measure induced by Euclidean Lebesgue measure, without probability normalization. -/
public noncomputable def boltzmannSurfaceMeasure : Measure BoltzmannSphere :=
  (volume : Measure BoltzmannVelocity).toSphere

/-- The pair of velocities after a binary elastic collision in the sigma representation. -/
public noncomputable def boltzmannPostCollision (v w : BoltzmannVelocity) (σ : BoltzmannSphere) :
    BoltzmannVelocity × BoltzmannVelocity :=
  ((1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • (σ : BoltzmannVelocity),
   (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • (σ : BoltzmannVelocity))

/-- A scattering cosine with its angular-domain bounds. -/
public noncomputable def boltzmannCosine (σ : BoltzmannSphere) (u : BoltzmannVelocity) :
    Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.cos (angle (σ : BoltzmannVelocity) u),
    Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The incoming relative direction, defined away from equal velocities. -/
public noncomputable def boltzmannIncomingDirection (v w : BoltzmannVelocity) (h : v ≠ w) :
    BoltzmannSphere :=
  ⟨‖v - w‖⁻¹ • (v - w), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))⟩

/-- Reverse a scattering direction for exchange of the two particles. -/
public def boltzmannNegDirection (σ : BoltzmannSphere) : BoltzmannSphere :=
  ⟨-(σ : BoltzmannVelocity), by
    simp⟩

/-- The pre/post change of variables; its arbitrary diagonal extension is the identity. -/
public noncomputable def boltzmannCollisionTransform
    (x : (BoltzmannVelocity × BoltzmannVelocity) × BoltzmannSphere) :
    (BoltzmannVelocity × BoltzmannVelocity) × BoltzmannSphere :=
  if h : x.1.1 ≠ x.1.2 then
    (boltzmannPostCollision x.1.1 x.1.2 x.2, boltzmannIncomingDirection x.1.1 x.1.2 h)
  else x

/-- The product Lebesgue and surface measure `dv dv_* dσ`. -/
public noncomputable def boltzmannCollisionMeasure :
    Measure ((BoltzmannVelocity × BoltzmannVelocity) × BoltzmannSphere) :=
  ((volume : Measure BoltzmannVelocity).prod volume).prod boltzmannSurfaceMeasure

/-- The collision weight is zero on the diagonal, where the kernel is not defined. -/
public noncomputable def boltzmannWeight (B : BoltzmannKernel)
    (v w : BoltzmannVelocity) (σ : BoltzmannSphere) : ℝ :=
  if h : v ≠ w then
    B (⟨‖v - w‖, norm_pos_iff.mpr (sub_ne_zero.mpr h)⟩, boltzmannCosine σ (v - w))
  else 0

/-- Gain from collisions with the prescribed outgoing velocity. -/
public noncomputable def boltzmannGain (B : BoltzmannKernel) (f : BoltzmannVelocity → ℝ≥0)
    (v : BoltzmannVelocity) (p : BoltzmannVelocity × BoltzmannSphere) : ℝ :=
  let post := boltzmannPostCollision v p.1 p.2
  boltzmannWeight B v p.1 p.2 * ((f post.1 : ℝ) * (f post.2 : ℝ))

/-- Loss from collisions with the prescribed incoming velocity. -/
public noncomputable def boltzmannLoss (B : BoltzmannKernel) (f : BoltzmannVelocity → ℝ≥0)
    (v : BoltzmannVelocity) (p : BoltzmannVelocity × BoltzmannSphere) : ℝ :=
  boltzmannWeight B v p.1 p.2 * ((f v : ℝ) * (f p.1 : ℝ))

/-- The gain-minus-loss collision integrand. -/
public noncomputable def boltzmannIntegrand (B : BoltzmannKernel)
    (f : BoltzmannVelocity → ℝ≥0) (v : BoltzmannVelocity)
    (p : BoltzmannVelocity × BoltzmannSphere) : ℝ :=
  boltzmannGain B f v p - boltzmannLoss B f v p

/-- The collision operator on the domain where its integrand is absolutely integrable. -/
public noncomputable def elasticBoltzmannCollisionOperator (B : BoltzmannKernel)
    (f : BoltzmannVelocity → ℝ≥0)
    (v : {v : BoltzmannVelocity // Integrable (boltzmannIntegrand B f v)
      ((volume : Measure BoltzmannVelocity).prod boltzmannSurfaceMeasure)}) : ℝ :=
  ∫ p, boltzmannIntegrand B f v.1 p ∂((volume : Measure BoltzmannVelocity).prod
    boltzmannSurfaceMeasure)

/-- The sigma representation of the spatially homogeneous elastic Boltzmann operator, together
with the collision-map properties belonging to its definition. Total velocity, kinetic energy
(the sum of squared speeds), and relative speed are conserved. Exchanging incoming particles
and negating the scattering direction exchanges the outgoing particles. Away from the diagonal,
the actual pre/post transformation is an involution preserving `dv dv_* dσ` and the kernel value.
The scattering cosine equals the normalized inner product, with values in `[-1, 1]`.

The kernel and density are measurable and nonnegative. The standing angular cutoff uses
`C ≥ 0`, `0 ≤ γ ≤ 1`, and the bound `C (1 + r)^γ` for every positive relative speed and every
incoming unit direction. Angular integrability is explicit: the finite cutoff integral is a
Lebesgue integral, not the default value assigned to a divergent Bochner integral. The density
has integrable weighted moment `(1 + ‖v‖)^(2 + γ) f(v)`; a second moment alone is not substituted.
The operator is defined only at velocities with an absolutely integrable collision integrand;
when gain and loss are separately integrable, it is their difference. The sphere measure is
surface measure, not normalized probability measure. The diagonal collision weight is zero,
so the positive-speed kernel is never evaluated at zero.

For a time-dependent density, this operator is the right-hand side of the homogeneous equation
`∂ₜ f = Q(f, f)`. No assertion of solution existence or a non-cutoff weak operator is made.

Sources: C. Villani, *A review of mathematical topics in collisional kinetic theory*, Handbook
of Mathematical Fluid Dynamics I (2002), doi:10.1016/S1874-5792(02)80004-0; M. Kardar,
*Statistical Mechanics I*, MIT OpenCourseWare 8.333, Fall 2013, Lecture Note 9, Section III.E,
Eqs. (III.44)–(III.47); L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter
Gasmolekülen*, Sitzungsberichte der Kaiserlichen Akademie der Wissenschaften in Wien 66
(1872), 275–370. -/
public theorem_wanted elastic_boltzmann_collision_operator :
    (∀ (v w : BoltzmannVelocity) (σ : BoltzmannSphere),
      let post := boltzmannPostCollision v w σ
      post.1 + post.2 = v + w ∧
      ‖post.1‖ ^ 2 + ‖post.2‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 ∧
      ‖post.1 - post.2‖ = ‖v - w‖ ∧
      boltzmannPostCollision w v (boltzmannNegDirection σ) = (post.2, post.1) ∧
      (v ≠ w → (boltzmannCosine σ (v - w) : ℝ) =
        inner ℝ (σ : BoltzmannVelocity) (v - w) / ‖v - w‖)) ∧
    (∀ x : (BoltzmannVelocity × BoltzmannVelocity) × BoltzmannSphere,
      x.1.1 ≠ x.1.2 →
      (boltzmannCollisionTransform x).1.1 ≠ (boltzmannCollisionTransform x).1.2 ∧
      boltzmannCollisionTransform (boltzmannCollisionTransform x) = x) ∧
    MeasurePreserving boltzmannCollisionTransform
      boltzmannCollisionMeasure boltzmannCollisionMeasure ∧
    (∀ (B : BoltzmannKernel)
        (x : (BoltzmannVelocity × BoltzmannVelocity) × BoltzmannSphere),
      let y := boltzmannCollisionTransform x
      boltzmannWeight B y.1.1 y.1.2 y.2 = boltzmannWeight B x.1.1 x.1.2 x.2) ∧
    (∀ (B : BoltzmannKernel) (hB : Measurable B) (C γ : ℝ)
        (hC : 0 ≤ C) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
        (hAngular : ∀ (r : Set.Ioi (0 : ℝ)) (k : BoltzmannSphere),
          Integrable (fun σ : BoltzmannSphere => (B (r, boltzmannCosine σ k) : ℝ))
            boltzmannSurfaceMeasure)
        (hCutoff : ∀ (r : Set.Ioi (0 : ℝ)) (k : BoltzmannSphere),
          (∫ σ : BoltzmannSphere, (B (r, boltzmannCosine σ k) : ℝ)
            ∂boltzmannSurfaceMeasure) ≤ C * (1 + (r : ℝ)) ^ γ)
        (f : BoltzmannVelocity → ℝ≥0) (hf : Measurable f)
        (hMoment : Integrable (fun v => (1 + ‖v‖) ^ (2 + γ) * (f v : ℝ))
          (volume : Measure BoltzmannVelocity)),
      (∀ (v : BoltzmannVelocity)
          (hAbs : Integrable (boltzmannIntegrand B f v)
            ((volume : Measure BoltzmannVelocity).prod boltzmannSurfaceMeasure)),
        elasticBoltzmannCollisionOperator B f ⟨v, hAbs⟩ =
          ∫ w, ∫ σ : BoltzmannSphere,
            boltzmannWeight B v w σ *
              ((f (boltzmannPostCollision v w σ).1 : ℝ) *
                (f (boltzmannPostCollision v w σ).2 : ℝ) - (f v : ℝ) * (f w : ℝ))
            ∂boltzmannSurfaceMeasure) ∧
      (∀ (v : BoltzmannVelocity)
          (hGain : Integrable (boltzmannGain B f v)
            ((volume : Measure BoltzmannVelocity).prod boltzmannSurfaceMeasure))
          (hLoss : Integrable (boltzmannLoss B f v)
            ((volume : Measure BoltzmannVelocity).prod boltzmannSurfaceMeasure)),
        elasticBoltzmannCollisionOperator B f ⟨v, hGain.sub hLoss⟩ =
          (∫ w, ∫ σ : BoltzmannSphere, boltzmannGain B f v (w, σ)
            ∂boltzmannSurfaceMeasure) -
          ∫ w, ∫ σ : BoltzmannSphere, boltzmannLoss B f v (w, σ)
            ∂boltzmannSurfaceMeasure))

end WantedExt.Physics
