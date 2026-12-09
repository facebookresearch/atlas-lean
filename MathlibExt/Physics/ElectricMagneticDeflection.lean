/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Electric-slab and magnetic-circle deflection

The theorem gives the electric slab trajectory and outgoing line, the complete magnetic
circle, and the reconstruction formulas under the hypotheses stated on the theorem.
Electric endpoint values follow from continuity. Magnetic uniqueness follows from the
squared velocity difference, and the complex argument supplies every point on the circle.

Source: H. Becquerel, “Déviation du rayonnement du radium dans un champ électrique”,
*Comptes rendus hebdomadaires des séances de l'Académie des sciences* 130 (1900), 809–815,
especially 811–812. Historical charge measurements: P. Curie and M. P. Curie, “Sur la charge
électrique des rayons déviables du radium”, ibid. 130 (1900), 647–650.
-/

open Set Matrix Real

private theorem slab_velocity {τ : ℝ} (hτ : 0 < τ)
    (u : ℝ → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (hu : ContinuousOn u (Ici 0))
    (hd : ∀ t ∈ Ioo 0 τ, HasDerivAt u a t) :
    ∀ t ∈ Icc 0 τ, u t = u 0 + t • a := by
  let f : ℝ → Fin 3 → ℝ := fun t => u t - t • a
  have hf : ∀ t ∈ Ioo 0 τ, HasDerivAt f 0 t := by
    intro t ht
    simpa [f] using (hd t ht).fun_sub ((hasDerivAt_id t).smul_const a)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) τ).isPreconnected
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv)
  have hc' : EqOn f (fun _ => c) (Icc 0 τ) :=
    Set.EqOn.of_subset_closure hc ((hu.mono Icc_subset_Ici_self).sub
      (continuous_id.smul continuous_const).continuousOn) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hτ.ne])
  have hc₀ := hc' (left_mem_Icc.mpr hτ.le)
  simp only [f, zero_smul, sub_zero] at hc₀
  intro t ht
  have ht' := hc' ht
  change u t - t • a = c at ht'
  rw [← hc₀] at ht'
  exact sub_eq_iff_eq_add.mp ht'

private theorem free_velocity {τ : ℝ} (hτ : 0 ≤ τ)
    (u : ℝ → Fin 3 → ℝ) (hu : ContinuousOn u (Ici 0))
    (hd : ∀ t ∈ Ioi τ, HasDerivAt u 0 t) :
    ∀ t ∈ Ici τ, u t = u τ := by
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi τ).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  have hc' : EqOn u (fun _ => c) (Ici τ) :=
    Set.EqOn.of_subset_closure hc (hu.mono (Ici_subset_Ici.mpr hτ)) continuousOn_const
      Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro t ht
  exact (hc' ht).trans (hc' self_mem_Ici).symm

private theorem slab_position {τ : ℝ}
    (x u : ℝ → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ∀ t ∈ Icc 0 τ, u t = u 0 + t • a) (hx₀ : x 0 = 0) :
    ∀ t ∈ Icc 0 τ, x t = t • u 0 + (t ^ 2 / 2) • a := by
  let X : ℝ → Fin 3 → ℝ := fun t => t • u 0 + (t ^ 2 / 2) • a
  have hX : ∀ t, HasDerivAt X (u 0 + t • a) t := by
    intro t
    convert! ((hasDerivAt_id t).smul_const (u 0)).fun_add
      (((hasDerivAt_id t).pow 2).div_const 2 |>.smul_const a) using 1
    simp
  apply eq_of_has_deriv_right_eq
    (f' := fun t => u 0 + t • a)
    (fun t ht => (hu t (Ico_subset_Icc_self ht)) ▸
      (hx t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t _ => (hX t).hasDerivWithinAt)
    (fun t ht => (hx t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t _ => (hX t).continuousAt.continuousWithinAt)
    (by simp [X, hx₀])

private theorem free_position {τ : ℝ} (hτ : 0 ≤ τ)
    (x u : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ∀ t ∈ Ici τ, u t = u τ) :
    ∀ t ∈ Ici τ, x t = x τ + (t - τ) • u τ := by
  intro t ht
  let X : ℝ → Fin 3 → ℝ := fun s => x τ + (s - τ) • u τ
  have hX : ∀ s, HasDerivAt X (u τ) s := by
    intro s
    simpa [X] using (hasDerivAt_const s (x τ)).fun_add
      (((hasDerivAt_id s).sub_const τ).smul_const (u τ))
  exact eq_of_has_deriv_right_eq
    (fun s hs => (hu s hs.1) ▸
      (hx s (hτ.trans hs.1)).mono (Ici_subset_Ici.mpr (hτ.trans hs.1)))
    (fun s _ => (hX s).hasDerivWithinAt)
    (fun s hs => (hx s (hτ.trans hs.1)).continuousWithinAt.mono
      (fun z hz => hτ.trans hz.1))
    (fun s _ => (hX s).continuousAt.continuousWithinAt)
    (by simp [X]) t (right_mem_Icc.mpr ht)

private theorem magnetic_unique (α : ℝ) (b : Fin 3 → ℝ)
    (w W : ℝ → Fin 3 → ℝ) (h₀ : w 0 = W 0)
    (hw : ∀ t, HasDerivAt w (α • (w t ⨯₃ b)) t)
    (hW : ∀ t, HasDerivAt W (α • (W t ⨯₃ b)) t) : w = W := by
  let d : ℝ → Fin 3 → ℝ := fun t => w t - W t
  have hd : ∀ t, HasDerivAt d (α • (d t ⨯₃ b)) t := by
    intro t
    convert! (hw t).fun_sub (hW t) using 1
    ext i
    fin_cases i <;> simp [d, cross_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring
  let F : ℝ → ℝ := fun t => (d t 0) ^ 2 + (d t 1) ^ 2 + (d t 2) ^ 2
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h := hasDerivAt_pi.mp (hd t)
    convert! ((h 0).pow 2 |>.fun_add ((h 1).pow 2)).fun_add ((h 2).pow 2) using 1
    simp [Pi.smul_apply, smul_eq_mul, cross_apply]
    ring
  have hF₀ : F 0 = 0 := by simp [F, d, h₀]
  have hFt : ∀ t, F t = 0 := fun t =>
    (is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
      (fun s => (hF s).deriv) t 0).trans hF₀
  funext t
  have h := hFt t
  dsimp [F] at h
  have h0 : d t 0 = 0 := by nlinarith [sq_nonneg (d t 1), sq_nonneg (d t 2)]
  have h1 : d t 1 = 0 := by nlinarith [sq_nonneg (d t 0), sq_nonneg (d t 2)]
  have h2 : d t 2 = 0 := by nlinarith [sq_nonneg (d t 0), sq_nonneg (d t 1)]
  have he : d t = 0 := by ext i; fin_cases i <;> assumption
  exact sub_eq_zero.mp he

private theorem magnetic_velocity {q m v B : ℝ} (hm : m ≠ 0) (hB : B ≠ 0)
    (b : Fin 3 → ℝ) (hb₀ : b 0 = 0) (hb : b 1 ^ 2 + b 2 ^ 2 = B ^ 2)
    (w : ℝ → Fin 3 → ℝ) (hw₀ : w 0 = ![v, 0, 0])
    (hw : ∀ t, HasDerivAt w ((q / m) • (w t ⨯₃ b)) t) :
    ∀ t, w t = ![v * cos (q * B / m * t),
      -(v * (b 2 / B) * sin (q * B / m * t)),
      v * (b 1 / B) * sin (q * B / m * t)] := by
  let k := q * B / m
  let W : ℝ → Fin 3 → ℝ := fun t =>
    ![v * cos (k * t), -(v * (b 2 / B) * sin (k * t)),
      v * (b 1 / B) * sin (k * t)]
  have hW : ∀ t, HasDerivAt W ((q / m) • (W t ⨯₃ b)) t := by
    intro t
    have ht := (hasDerivAt_id t).const_mul k
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! ht.cos.const_mul v using 1
      simp [W, cross_apply, Pi.smul_apply, smul_eq_mul, k]
      field_simp
      nlinarith only [congrArg (fun s : ℝ => q * v * sin (q * B * t / m) * s) hb]
    · convert! (ht.sin.const_mul (v * (b 2 / B))).neg using 1
      simp [W, cross_apply, Pi.smul_apply, smul_eq_mul, k, hb₀]
      field_simp
    · convert! ht.sin.const_mul (v * (b 1 / B)) using 1
      simp [W, cross_apply, Pi.smul_apply, smul_eq_mul, k, hb₀]
      field_simp
  have h := magnetic_unique (q / m) b w W (by simpa [W] using hw₀) hw hW
  intro t
  exact congr_fun h t

private theorem magnetic_position {q m v B : ℝ} (hq : q ≠ 0) (hm : m ≠ 0)
    (hB : B ≠ 0) (b : Fin 3 → ℝ) (y w : ℝ → Fin 3 → ℝ)
    (hy : ∀ t, HasDerivAt y (w t) t) (hy₀ : y 0 = 0)
    (hw : ∀ t, w t = ![v * cos (q * B / m * t),
      -(v * (b 2 / B) * sin (q * B / m * t)),
      v * (b 1 / B) * sin (q * B / m * t)]) :
    ∀ t, y t = ![m * v / (q * B) * sin (q * B / m * t),
      -(m * v / (q * B) * (b 2 / B) * (1 - cos (q * B / m * t))),
      m * v / (q * B) * (b 1 / B) * (1 - cos (q * B / m * t))] := by
  let k := q * B / m
  let r := m * v / (q * B)
  let Y : ℝ → Fin 3 → ℝ := fun t => ![r * sin (k * t),
    -(r * (b 2 / B) * (1 - cos (k * t))), r * (b 1 / B) * (1 - cos (k * t))]
  have hY : ∀ t, HasDerivAt Y (w t) t := by
    intro t
    rw [hw t]
    have ht := (hasDerivAt_id t).const_mul k
    have hc := (hasDerivAt_const t (1 : ℝ)).fun_sub ht.cos
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! ht.sin.const_mul r using 1
      simp [r, k]
      field_simp
    · convert! (hc.const_mul (r * (b 2 / B))).neg using 1
      simp [r, k]
      field_simp
    · convert! hc.const_mul (r * (b 1 / B)) using 1
      simp [r, k]
      field_simp
  let d := fun t => y t - Y t
  have hd : ∀ t, HasDerivAt d 0 t := by
    intro t
    simpa [d] using (hy t).fun_sub (hY t)
  have hd₀ : d 0 = 0 := by simp [d, Y, hy₀]
  intro t
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hd₀] at h
  exact sub_eq_zero.mp h

private theorem magnetic_circle {r k B : ℝ} (hr : r ≠ 0) (hk : k ≠ 0)
    (hB : B ≠ 0) (b : Fin 3 → ℝ) (hb₀ : b 0 = 0)
    (hb : b 1 ^ 2 + b 2 ^ 2 = B ^ 2) :
    let Y : ℝ → Fin 3 → ℝ := fun t => ![r * sin (k * t),
      -(r * (b 2 / B) * (1 - cos (k * t))),
      r * (b 1 / B) * (1 - cos (k * t))]
    ∃ c : Fin 3 → ℝ, range Y = {p | (p - c) ⬝ᵥ b = 0 ∧
      √((p - c) ⬝ᵥ (p - c)) = |r|} := by
  dsimp only
  let Y : ℝ → Fin 3 → ℝ := fun t => ![r * sin (k * t),
    -(r * (b 2 / B) * (1 - cos (k * t))), r * (b 1 / B) * (1 - cos (k * t))]
  let c : Fin 3 → ℝ := ![0, -(r * (b 2 / B)), r * (b 1 / B)]
  have hYc : ∀ t, Y t - c = ![r * sin (k * t),
      r * (b 2 / B) * cos (k * t), -(r * (b 1 / B) * cos (k * t))] := by
    intro t
    ext i
    fin_cases i <;> simp [Y, c] <;> ring
  refine ⟨c, Set.ext fun p => ?_⟩
  constructor
  · rintro ⟨t, rfl⟩
    change (Y t - c) ⬝ᵥ b = 0 ∧ √((Y t - c) ⬝ᵥ (Y t - c)) = |r|
    rw [hYc]
    constructor
    · simp [dotProduct, Fin.sum_univ_succ, hb₀]
      ring
    · apply (sqrt_eq_iff_mul_self_eq_of_pos (abs_pos.mpr hr)).mpr
      simp [dotProduct, Fin.sum_univ_succ, ← sq, sq_abs]
      field_simp
      have ht := sin_sq_add_cos_sq (k * t)
      nlinarith only [congrArg (fun s : ℝ => cos (k * t) ^ 2 * s) hb,
        congrArg (fun s : ℝ => B ^ 2 * s) ht]
  · intro hp
    let z : Fin 3 → ℝ := p - c
    have hp₀ : z 1 * b 1 + z 2 * b 2 = 0 := by
      simpa [z, dotProduct, Fin.sum_univ_succ, hb₀] using hp.1
    have hp₂ : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = r ^ 2 := by
      have h := (sqrt_eq_iff_mul_self_eq_of_pos (abs_pos.mpr hr)).mp hp.2
      simpa [z, dotProduct, Fin.sum_univ_succ, ← sq, sq_abs, add_assoc] using h.symm
    let d : ℝ := (-z 1 * b 2 + z 2 * b 1) / B
    have hd : d ^ 2 = z 1 ^ 2 + z 2 ^ 2 := by
      dsimp [d]
      field_simp
      nlinarith only [congrArg (fun s : ℝ => (z 1 ^ 2 + z 2 ^ 2) * s) hb,
        congrArg (fun s : ℝ => s ^ 2) hp₀]
    have hz₁ : z 1 = -(d * (b 2 / B)) := by
      dsimp [d]
      field_simp
      nlinarith only [congrArg (fun s : ℝ => z 1 * s) hb,
        congrArg (fun s : ℝ => b 1 * s) hp₀]
    have hz₂ : z 2 = d * (b 1 / B) := by
      dsimp [d]
      field_simp
      nlinarith only [congrArg (fun s : ℝ => z 2 * s) hb,
        congrArg (fun s : ℝ => b 2 * s) hp₀]
    let Z : ℂ := ⟨-d / r, z 0 / r⟩
    have hZ : ‖Z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
      field_simp
      nlinarith only [hd, hp₂]
    have hcos : cos Z.arg = -d / r := by
      simpa [hZ, Z] using Complex.norm_mul_cos_arg Z
    have hsin : sin Z.arg = z 0 / r := by
      simpa [hZ, Z] using Complex.norm_mul_sin_arg Z
    refine ⟨Z.arg / k, ?_⟩
    change Y (Z.arg / k) = p
    have ht : k * (Z.arg / k) = Z.arg := by field_simp
    have he : Y (Z.arg / k) - c = z := by
      rw [hYc, ht, hcos, hsin]
      ext i
      fin_cases i
      · change r * (z 0 / r) = z 0
        field_simp
      · change r * (b 2 / B) * (-d / r) = z 1
        rw [hz₁]
        field_simp
      · change -(r * (b 1 / B) * (-d / r)) = z 2
        rw [hz₂]
        field_simp
    simpa only [z, sub_left_inj] using he

namespace MathlibExt.Physics

/-- **Electric-slab and magnetic-circle deflection of a Newtonian charge.**
A Newtonian point charge enters a uniform transverse electric slab at the origin with
velocity `v e₁`. Its charge is nonzero, its mass, entry speed and slab length are positive, and
the screen is a nonnegative distance `h` beyond the slab. The electric field `E` is signed. The
electric position `x` has velocity `u` on nonnegative times; `u` is right-continuous at entry
and continuous across the exit, has acceleration `(q E / m) e₂` before the exit time `τ`, and
zero acceleration afterwards. Acceleration is specified on open intervals, allowing jumps at
sharp field edges. The exit condition is `x τ 0 = ℓ`; the conclusions also establish the slab
traversal time.

In the slab, `x₂ = q E x₁² / (2 m v²)`, `x₃ = 0` and `u₁ = v`. The entry is the vertex
when `E ≠ 0`, with horizontal tangent; when `E = 0` the path is the axis. The signed exit angle
lies in `(-π/2, π/2)` and has tangent `q E ℓ / (m v²)`. The outgoing straight line's backward
extension passes through `(ℓ/2, 0, 0)`, and the screen displacement is
`δ = q E ℓ (ℓ/2 + h) / (m v²)`.

In a separate experiment, `y` has velocity `w` and obeys the magnetic Lorentz equation without
electric force, with the same charge, mass and initial velocity, and a constant field `b` of
magnitude `B > 0` perpendicular to that velocity. Its image is the circle in the plane normal
to `b` of radius `ρ = m v / (|q| B)`. If `E ≠ 0`, then `δ ≠ 0`, the two deflections determine
`v = |E| ℓ (ℓ/2 + h) / (|δ| B ρ)` and
`|q| / m = v / (B ρ) = |E| ℓ (ℓ/2 + h) / (|δ| (B ρ)²)`, and `q` has the sign of `δ / E`.

This is the sharp-edge, vacuum, single-speed Newtonian idealization. Historical measurements
and relativistic corrections are outside the statement. Coordinates use `Fin 3 → ℝ`, with
Euclidean lengths computed from the dot product rather than the function-space norm.

Source: H. Becquerel, “Déviation du rayonnement du radium dans un champ électrique”,
*Comptes rendus hebdomadaires des séances de l'Académie des sciences* 130 (1900), 809–815,
especially 811–812. Historical charge measurements: P. Curie and M. P. Curie, “Sur la charge
électrique des rayons déviables du radium”, ibid. 130 (1900), 647–650. -/
public theorem electric_magnetic_deflection {q m v ℓ h E B τ : ℝ}
    (hq : q ≠ 0) (hm : 0 < m) (hv : 0 < v) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hB : 0 < B) (hτ : 0 < τ) (x u y w : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![v, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 τ, HasDerivAt u ((q * E / m) • ![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi τ, HasDerivAt u 0 t) (hExit : x τ 0 = ℓ)
    (b : Fin 3 → ℝ) (hb : √(b ⬝ᵥ b) = B) (hPerp : w 0 ⬝ᵥ b = 0)
    (hy : ∀ t, HasDerivAt y (w t) t) (hy₀ : y 0 = 0) (hw₀ : w 0 = ![v, 0, 0])
    (hLorentz : ∀ t, HasDerivAt w ((q / m) • (w t ⨯₃ b)) t) :
    let θ : ℝ := arctan (u τ 1 / u τ 0)
    let L : ℝ → Fin 3 → ℝ := fun t => x τ + (t - τ) • u τ
    let tScreen : ℝ := (ℓ + h) / v
    let δ : ℝ := x tScreen 1
    let ρ : ℝ := m * v / (|q| * B)
    τ = ℓ / v ∧
    (∀ t ∈ Icc 0 τ,
      x t 0 = v * t ∧ x t 0 ∈ Icc 0 ℓ ∧
      x t 1 = q * E / (2 * m * v ^ 2) * (x t 0) ^ 2 ∧ x t 2 = 0 ∧
      u t 0 = v) ∧
    (θ ∈ Ioo (-(π / 2)) (π / 2) ∧ tan θ = q * E * ℓ / (m * v ^ 2) ∧
      u τ = ![v, v * tan θ, 0] ∧
      (∀ t ∈ Ici τ, x t = L t) ∧ L (τ / 2) = ![ℓ / 2, 0, 0]) ∧
    (τ ≤ tScreen ∧ x tScreen 0 = ℓ + h ∧ x tScreen 2 = 0 ∧
      δ = q * E * ℓ / (m * v ^ 2) * (ℓ / 2 + h)) ∧
    (0 < ρ ∧ ∃ c : Fin 3 → ℝ,
      range y = {p : Fin 3 → ℝ | (p - c) ⬝ᵥ b = 0 ∧
        √((p - c) ⬝ᵥ (p - c)) = ρ}) ∧
    (E ≠ 0 → δ ≠ 0 ∧
      v = |E| * ℓ * (ℓ / 2 + h) / (|δ| * B * ρ) ∧
      |q| / m = v / (B * ρ) ∧
      |q| / m = |E| * ℓ * (ℓ / 2 + h) / (|δ| * (B * ρ) ^ 2) ∧
      SignType.sign q = SignType.sign (δ / E))
    := by
  dsimp only
  let a := q * E / m
  have hU := slab_velocity hτ u ((q * E / m) • ![0, 1, 0]) hu hElectric
  have hX := slab_position x u ((q * E / m) • ![0, 1, 0]) hx hU hx₀
  have hUs : ∀ t ∈ Icc 0 τ, u t = ![v, a * t, 0] := by
    intro t ht
    rw [hU t ht, hu₀]
    ext i
    fin_cases i <;> simp [a]
    ring
  have hXs : ∀ t ∈ Icc 0 τ, x t = ![v * t, a * t ^ 2 / 2, 0] := by
    intro t ht
    rw [hX t ht, hu₀]
    ext i
    fin_cases i <;> simp [a] <;> ring
  have hUt := hUs τ (right_mem_Icc.mpr hτ.le)
  have hXt := hXs τ (right_mem_Icc.mpr hτ.le)
  have hvt : v * τ = ℓ := by simpa [hXt] using hExit
  have htime : τ = ℓ / v := (eq_div_iff hv.ne').mpr (by nlinarith only [hvt])
  have hUf := free_velocity hτ.le u hu hFree
  have hXf := free_position hτ.le x u hx hUf
  have htangent : tan (arctan (u τ 1 / u τ 0)) = q * E * ℓ / (m * v ^ 2) := by
    rw [tan_arctan, hUt, htime]
    simp [a]
    field_simp
  have hscreenTime : τ ≤ (ℓ + h) / v := by
    rw [htime]
    exact (div_le_div_iff_of_pos_right hv).mpr (le_add_of_nonneg_right hh)
  have hscreen : x ((ℓ + h) / v) =
      ![ℓ + h, q * E * ℓ / (m * v ^ 2) * (ℓ / 2 + h), 0] := by
    rw [hXf _ hscreenTime, hXt, hUt, htime]
    ext i
    fin_cases i <;> simp [a] <;> field_simp <;> ring
  have hb₀ : b 0 = 0 := by
    rw [hw₀] at hPerp
    have hp : v * b 0 = 0 := by simpa [dotProduct, Fin.sum_univ_succ] using hPerp
    exact (mul_eq_zero.mp hp).resolve_left hv.ne'
  have hbSq : b 1 ^ 2 + b 2 ^ 2 = B ^ 2 := by
    have hs' := (sqrt_eq_iff_mul_self_eq_of_pos hB).mp hb
    simpa [dotProduct, Fin.sum_univ_succ, hb₀, ← sq] using hs'.symm
  have hW := magnetic_velocity hm.ne' hB.ne' b hb₀ hbSq w hw₀ hLorentz
  have hY := magnetic_position hq hm.ne' hB.ne' b y w hy hy₀ hW
  have hcircle := magnetic_circle
    (div_ne_zero (mul_ne_zero hm.ne' hv.ne') (mul_ne_zero hq hB.ne'))
    (div_ne_zero (mul_ne_zero hq hB.ne') hm.ne') hB.ne' b hb₀ hbSq
  have hradius : |m * v / (q * B)| = m * v / (|q| * B) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hv, abs_of_pos hB]
  have hρ : 0 < m * v / (|q| * B) :=
    div_pos (mul_pos hm hv) (mul_pos (abs_pos.mpr hq) hB)
  refine ⟨htime, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hXs t ht, hUs t ht]
    change v * t = v * t ∧ v * t ∈ Icc 0 ℓ ∧
      a * t ^ 2 / 2 = q * E / (2 * m * v ^ 2) * (v * t) ^ 2 ∧
      (0 : ℝ) = 0 ∧ v = v
    refine ⟨rfl, ⟨mul_nonneg hv.le ht.1, ?_⟩, ?_, rfl, rfl⟩
    · nlinarith only [hvt, ht.2, hv]
    · dsimp [a]
      field_simp
  · refine ⟨arctan_mem_Ioo _, htangent, ?_, hXf, ?_⟩
    · rw [htangent, hUt, htime]
      ext i
      fin_cases i <;> simp [a]
      field_simp
    · rw [hXt, hUt, htime]
      ext i
      fin_cases i <;> simp [a] <;> field_simp <;> ring
  · exact ⟨hscreenTime, by simp [hscreen], by simp [hscreen], by simp [hscreen]⟩
  · refine ⟨hρ, ?_⟩
    obtain ⟨c, hc⟩ := hcircle
    refine ⟨c, ?_⟩
    have hyEq : y = fun t => ![m * v / (q * B) * sin (q * B / m * t),
        -(m * v / (q * B) * (b 2 / B) * (1 - cos (q * B / m * t))),
        m * v / (q * B) * (b 1 / B) * (1 - cos (q * B / m * t))] := funext hY
    simpa only [hyEq, hradius] using hc
  · intro hE
    have hD : x ((ℓ + h) / v) 1 = q * E * ℓ / (m * v ^ 2) * (ℓ / 2 + h) := by
      simp [hscreen]
    have hs : 0 < ℓ / 2 + h := by linarith
    have hDne : x ((ℓ + h) / v) 1 ≠ 0 := by
      rw [hD]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hq hE) hℓ.ne')
        (mul_ne_zero hm.ne' (pow_ne_zero 2 hv.ne'))) hs.ne'
    have hAbs : |x ((ℓ + h) / v) 1| =
        |q| * |E| * ℓ / (m * v ^ 2) * (ℓ / 2 + h) := by
      rw [hD, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hℓ,
        abs_mul, abs_of_pos hm, abs_pow, abs_of_pos hv, abs_of_pos hs]
    refine ⟨hDne, ?_, ?_, ?_, ?_⟩
    · rw [hAbs]
      field_simp
    · field_simp
    · rw [hAbs]
      field_simp
    · have heq : x ((ℓ + h) / v) 1 / E = q * (ℓ / (m * v ^ 2) * (ℓ / 2 + h)) := by
        rw [hD]
        field_simp
      have hp : 0 < ℓ / (m * v ^ 2) * (ℓ / 2 + h) := by positivity
      rw [heq, sign_mul, sign_pos hp, mul_one]

end MathlibExt.Physics
