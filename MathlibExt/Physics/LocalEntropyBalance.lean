/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local entropy balance

`WantedExt.Physics.entropyMaterialDeriv`, `WantedExt.Physics.entropyDivergence`, and
`WantedExt.Physics.entropyViscousPower` describe material differentiation, spatial divergence,
and viscous power in three-dimensional Euclidean space.

## Main results

`WantedExt.Physics.local_entropy_balance` derives the specific-volume identity, conservative
entropy balance, and bilinear entropy production from the local differentiability, positivity,
species constraints, continuity, species and energy balances, and Gibbs relation in its statement.
Private calculus helpers expand products, reciprocals, and finite sums before the balance-law
algebra cancels the pressure terms.

## References

S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962;
Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23); I. Prigogine, *Introduction to
Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III;
H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.
(Wiley, 1985), Chapter 14.
-/

namespace WantedExt.Physics

open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

/-- Material derivative `∂ₜf + v·∇ₓf` of a specific scalar quantity `f` in the
barycentric frame with velocity `v`: the time derivative at fixed position plus the
convective term, the inner product of `v` with the spatial gradient `∇ₓf`. -/
@[expose] public noncomputable def entropyMaterialDeriv (velocity : Event → Space) (f : Event → ℝ)
    (z : Event) : ℝ :=
  deriv (fun t => f (t, z.2)) z.1 +
    inner ℝ (velocity z) (gradient (fun x => f (z.1, x)) z.2)

/-- Spatial divergence `Σᵢ ∂ᵢFᵢ` of a vector field `F` in an orthonormal Cartesian
frame, at fixed time: the sum over `i : Fin 3` of the `i`-th component of the Fréchet
derivative in the `i`-th basis direction. -/
@[expose] public noncomputable def entropyDivergence (F : Event → Space) (z : Event) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun x => F (z.1, x)) z.2 (EuclideanSpace.single i 1)) i

/-- Viscous power per unit volume `Σᵢⱼ Πᵢⱼ ∂ⱼvᵢ` at fixed time: the contraction of
the viscous stress tensor `Π` with the velocity gradient, summing `stress i j` times
the velocity-gradient entry `∂ⱼ velocityᵢ` over `i j : Fin 3`. -/
@[expose] public noncomputable def entropyViscousPower (velocity : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ) (z : Event) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    stress z i j * (fderiv ℝ (fun x => velocity (z.1, x)) z.2 (EuclideanSpace.single j 1)) i

private theorem spatial_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Event → E) (z : Event) (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun x => f (z.1, x)) z.2 :=
  h.comp z.2 (differentiableAt_const z.1 |>.prodMk differentiableAt_id)

private theorem material_eq (velocity : Event → Space) (f : Event → ℝ)
    (z : Event) (h : DifferentiableAt ℝ f z) :
    entropyMaterialDeriv velocity f z = fderiv ℝ f z (1, velocity z) := by
  have ht := (h.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hx := (h.hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  simp only [Function.comp_def, id_eq] at ht hx
  simp only [entropyMaterialDeriv, inner_gradient_right, RCLike.conj_to_real]
  rw [ht, hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

private theorem material_mul (velocity : Event → Space) (f g : Event → ℝ)
    (z : Event) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    entropyMaterialDeriv velocity (fun w => f w * g w) z =
      f z * entropyMaterialDeriv velocity g z +
        g z * entropyMaterialDeriv velocity f z := by
  rw [material_eq velocity _ z (hf.fun_mul hg), material_eq velocity f z hf,
    material_eq velocity g z hg, fderiv_fun_mul hf hg]
  simp

private theorem material_inv (velocity : Event → Space) (f : Event → ℝ)
    (z : Event) (hf : DifferentiableAt ℝ f z) (hne : f z ≠ 0) :
    entropyMaterialDeriv velocity (fun w => 1 / f w) z =
      -(f z ^ 2)⁻¹ * entropyMaterialDeriv velocity f z := by
  have hi : DifferentiableAt ℝ (fun w => 1 / f w) z := by
    simpa only [one_div] using hf.fun_inv hne
  rw [material_eq velocity _ z hi, material_eq velocity f z hf]
  simp only [one_div]
  rw [fderiv_fun_comp z (differentiableAt_inv hne) hf, fderiv_inv]
  simp [mul_comm]

private theorem divergence_smul (f : Event → ℝ) (F : Event → Space) (z : Event)
    (hf : DifferentiableAt ℝ f z) (hF : DifferentiableAt ℝ F z) :
    entropyDivergence (fun w => f w • F w) z =
      f z * entropyDivergence F z +
        inner ℝ (F z) (gradient (fun x => f (z.1, x)) z.2) := by
  have hc (i : Fin 3) :
      fderiv ℝ (fun x => f (z.1, x)) z.2 (EuclideanSpace.single i 1) =
        (gradient (fun x => f (z.1, x)) z.2) i := by
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, conj_trivial] using
      (inner_gradient_right (f := fun x => f (z.1, x))
        (x := EuclideanSpace.single i 1) (y := z.2)).symm
  simp only [entropyDivergence, fderiv_fun_smul (spatial_diff f z hf)
    (spatial_diff F z hF), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private theorem divergence_add (F G : Event → Space) (z : Event)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    entropyDivergence (fun w => F w + G w) z =
      entropyDivergence F z + entropyDivergence G z := by
  simp [entropyDivergence, fderiv_fun_add (spatial_diff F z hF)
    (spatial_diff G z hG), Finset.sum_add_distrib]

private theorem divergence_sub (F G : Event → Space) (z : Event)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    entropyDivergence (fun w => F w - G w) z =
      entropyDivergence F z - entropyDivergence G z := by
  simp [entropyDivergence, fderiv_fun_sub (spatial_diff F z hF)
    (spatial_diff G z hG), Finset.sum_sub_distrib]

private theorem divergence_sum (K : ℕ) (F : Fin K → Event → Space) (z : Event)
    (hF : ∀ α, DifferentiableAt ℝ (F α) z) :
    entropyDivergence (fun w => ∑ α, F α w) z = ∑ α, entropyDivergence (F α) z := by
  simp only [entropyDivergence, fderiv_fun_sum (fun α _ => spatial_diff (F α) z (hF α)),
    sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_comm

private theorem conservative (ρ s : Event → ℝ) (velocity : Event → Space) (z : Event)
    (hρ : DifferentiableAt ℝ ρ z) (hs : DifferentiableAt ℝ s z)
    (hu : DifferentiableAt ℝ velocity z)
    (hm : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0) :
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w) z =
        ρ z * entropyMaterialDeriv velocity s z := by
  have hm' : entropyMaterialDeriv velocity ρ z +
      ρ z * entropyDivergence velocity z = 0 := by
    rw [divergence_smul ρ velocity z hρ hu] at hm
    simpa only [entropyMaterialDeriv, add_assoc, add_comm, add_left_comm] using hm
  have hp := material_mul velocity ρ s z hρ hs
  calc
    _ = entropyMaterialDeriv velocity (fun w => ρ w * s w) z +
        (ρ z * s z) * entropyDivergence velocity z := by
      rw [divergence_smul (fun w => ρ w * s w) velocity z (hρ.fun_mul hs) hu]
      simp only [entropyMaterialDeriv]
      ring
    _ = ρ z * entropyMaterialDeriv velocity s z + s z *
        (entropyMaterialDeriv velocity ρ z + ρ z * entropyDivergence velocity z) := by
      rw [hp]
      ring
    _ = _ := by rw [hm']; ring

/-- Local entropy balance and bilinear entropy production for a nonreacting finite-component
fluid in three-dimensional Euclidean space, from continuity, the species and internal-energy
balances, and the Gibbs relation along trajectories at the event. `velocity` is barycentric
velocity; `e`, `s`, `1 / ρ`, and `μ α` are specific internal energy, entropy, volume, and
chemical potentials. The species and internal-energy balances have no reaction or external
source terms. The specific Gibbs relation is assumed along fluid trajectories.

The conclusion gives the volume identity implied by mass conservation, the conservative entropy
balance with diffusive entropy flux `Js`, and production `σs` as heat and diffusion flux-force
products plus the viscous stress contraction. In this decomposition, the heat and diffusion
forces are `Xq` and `Xdiff`; this defines the forces used here but does not establish their
status in the literature.
All derivatives are spatial at fixed time except the time derivative in the material derivative
and in the conservative balances. Differentiability at the arbitrary event `z` is sufficient;
a smooth fluid satisfies these local hypotheses. `K > 0` makes the component family nonempty.
No momentum equation, no constitutive flux law (no Fick law), and no nonnegativity of entropy
production are asserted; Fick's laws are related reading, not hypotheses.

Sources: S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962;
Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23); I. Prigogine, *Introduction to
Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III;
H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.
(Wiley, 1985), Chapter 14. -/
public theorem local_entropy_balance
    (K : ℕ) (hK : 0 < K) (z : Event)
    (ρ e s T P : Event → ℝ) (velocity : Event → Space)
    (c μ : Fin K → Event → ℝ) (J : Fin K → Event → Space) (Jq : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ)
    (hρ : 0 < ρ z) (hT : 0 < T z)
    (hρ_diff : DifferentiableAt ℝ ρ z)
    (he_diff : DifferentiableAt ℝ e z)
    (hs_diff : DifferentiableAt ℝ s z)
    (hT_diff : DifferentiableAt ℝ T z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hvelocity_diff : DifferentiableAt ℝ velocity z)
    (hc_diff : ∀ α, DifferentiableAt ℝ (c α) z)
    (hμ_diff : ∀ α, DifferentiableAt ℝ (μ α) z)
    (hJ_diff : ∀ α, DifferentiableAt ℝ (J α) z)
    (hJq_diff : DifferentiableAt ℝ Jq z)
    (hstress_diff : DifferentiableAt ℝ stress z)
    (hc_sum : ∑ α : Fin K, c α z = 1)
    (hJ_sum : ∑ α : Fin K, J α z = 0)
    (hmass : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0)
    (hspecies : ∀ α, ρ z * entropyMaterialDeriv velocity (c α) z =
      -entropyDivergence (J α) z)
    (henergy : ρ z * entropyMaterialDeriv velocity e z =
      -entropyDivergence Jq z - P z * entropyDivergence velocity z +
        entropyViscousPower velocity stress z)
    (hgibbs : T z * entropyMaterialDeriv velocity s z =
      entropyMaterialDeriv velocity e z +
        P z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z -
        ∑ α : Fin K, μ α z * entropyMaterialDeriv velocity (c α) z) :
    let v : Event → ℝ := fun w => 1 / ρ w
    let Js : Event → Space := fun w =>
      (1 / T w) • (Jq w - ∑ α : Fin K, μ α w • J α w)
    let Xq : Event → Space := fun w => gradient (fun x => 1 / T (w.1, x)) w.2
    let Xdiff : Fin K → Event → Space := fun α w =>
      -gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2
    let σs : Event → ℝ := fun w =>
      inner ℝ (Jq w) (gradient (fun x => 1 / T (w.1, x)) w.2) -
        (∑ α : Fin K,
          inner ℝ (J α w) (gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2)) +
        (1 / T w) * entropyViscousPower velocity stress w
    ρ z * entropyMaterialDeriv velocity v z = entropyDivergence velocity z ∧
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z = σs z ∧
    σs z = inner ℝ (Jq z) (Xq z) +
      (∑ α : Fin K, inner ℝ (J α z) (Xdiff α z)) +
      (1 / T z) * entropyViscousPower velocity stress z
    := by
  have _ := hK
  have _ := he_diff
  have _ := hP_diff
  have _ := hc_diff
  have _ := hstress_diff
  have _ := hc_sum
  have _ := hJ_sum
  dsimp only
  have hρne := ne_of_gt hρ
  have hTne := ne_of_gt hT
  have hTi : DifferentiableAt ℝ (fun w => 1 / T w) z := by
    simpa only [one_div] using hT_diff.fun_inv hTne
  have hμT (α : Fin K) : DifferentiableAt ℝ (fun w => μ α w / T w) z := by
    simpa only [div_eq_mul_inv] using (hμ_diff α).fun_mul (hT_diff.fun_inv hTne)
  have hm : entropyMaterialDeriv velocity ρ z +
      ρ z * entropyDivergence velocity z = 0 := by
    rw [divergence_smul ρ velocity z hρ_diff hvelocity_diff] at hmass
    simpa only [entropyMaterialDeriv, add_assoc, add_comm, add_left_comm] using hmass
  have hv : ρ z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z =
      entropyDivergence velocity z := by
    rw [material_inv velocity ρ z hρ_diff hρne]
    field_simp
    nlinarith [hm]
  have hsum : (∑ α, μ α z * (ρ z * entropyMaterialDeriv velocity (c α) z)) =
      -(∑ α, μ α z * entropyDivergence (J α) z) := by
    simp only [hspecies, mul_neg, Finset.sum_neg_distrib]
  have hg : ρ z * T z * entropyMaterialDeriv velocity s z =
      -entropyDivergence Jq z + (∑ α, μ α z * entropyDivergence (J α) z) +
        entropyViscousPower velocity stress z := by
    calc
      _ = ρ z * (T z * entropyMaterialDeriv velocity s z) := by ring
      _ = ρ z * entropyMaterialDeriv velocity e z +
          P z * (ρ z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z) -
          ∑ α, μ α z * (ρ z * entropyMaterialDeriv velocity (c α) z) := by
        rw [hgibbs, mul_sub, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro α hα
          ring
      _ = _ := by rw [henergy, hv, hsum]; ring
  have hflux : (fun w => (1 / T w) • (Jq w - ∑ α, μ α w • J α w)) =
      (fun w => (1 / T w) • Jq w - ∑ α, (μ α w / T w) • J α w) := by
    funext w
    simp only [smul_sub, Finset.smul_sum, smul_smul, div_eq_mul_inv, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro α hα
    rw [mul_comm]
  have hflux_diff : DifferentiableAt ℝ
      (fun w => (1 / T w) • (Jq w - ∑ α, μ α w • J α w)) z :=
    hTi.fun_smul (hJq_diff.fun_sub (DifferentiableAt.fun_sum
      (fun α _ => (hμ_diff α).fun_smul (hJ_diff α))))
  have hd : entropyDivergence
      (fun w => (1 / T w) • (Jq w - ∑ α, μ α w • J α w)) z =
      (1 / T z) * entropyDivergence Jq z +
        inner ℝ (Jq z) (gradient (fun x => 1 / T (z.1, x)) z.2) -
        ∑ α, ((μ α z / T z) * entropyDivergence (J α) z +
          inner ℝ (J α z) (gradient (fun x => μ α (z.1, x) / T (z.1, x)) z.2)) := by
    rw [hflux, divergence_sub _ _ z (hTi.fun_smul hJq_diff)
      (DifferentiableAt.fun_sum (fun α _ => (hμT α).fun_smul (hJ_diff α))),
      divergence_smul _ _ z hTi hJq_diff,
      divergence_sum K _ z (fun α => (hμT α).fun_smul (hJ_diff α))]
    simp only [divergence_smul _ _ z (hμT _) (hJ_diff _)]
  have hsums : (∑ α, (μ α z / T z) * entropyDivergence (J α) z) =
      (1 / T z) * ∑ α, μ α z * entropyDivergence (J α) z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α hα
    ring
  refine ⟨hv, ?_, ?_⟩
  · rw [divergence_add _ _ z ((hρ_diff.fun_mul hs_diff).fun_smul hvelocity_diff)
      hflux_diff, ← add_assoc, conservative ρ s velocity z hρ_diff hs_diff
      hvelocity_diff hmass, hd, Finset.sum_add_distrib, hsums]
    have hg' : ρ z * entropyMaterialDeriv velocity s z =
        (1 / T z) * (-entropyDivergence Jq z +
          (∑ α, μ α z * entropyDivergence (J α) z) +
          entropyViscousPower velocity stress z) := by
      rw [← hg]
      field_simp
    rw [hg']
    ring
  · simp only [inner_neg_right, Finset.sum_neg_distrib]
    ring

end WantedExt.Physics
