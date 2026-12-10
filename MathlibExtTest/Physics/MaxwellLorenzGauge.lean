/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.MaxwellLorenzGauge

/-!
# Tests for Maxwell's equations in the Lorenz gauge

Quadratic spatial potentials give nonconstant electric and magnetic fields with nonzero
charge and current. A second pair of time-dependent potentials exercises Faraday's law
with nonzero time derivative of the magnetic field, and both wave equations with nonzero
second time derivatives. A mixed time-space polynomial preserves the Lorenz gauge, while
a quadratic time polynomial preserves the fields but violates that gauge.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26),
[free online edition](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the
gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge
equivalence, which follows by substituting the former into the latter.
-/

set_option backward.isDefEq.respectTransparency false

public section

namespace MathlibExtTest.Physics.MaxwellLorenzGauge

private noncomputable def φ (_ : Time) (x : Space 3) : ℝ := (x 0) ^ 2

private noncomputable def A (_ : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 1 ((x 0) ^ 2)

private noncomputable def E (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  -Space.grad (φ t) x - Time.deriv (fun s => A s x) t

private noncomputable def B (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  Space.curl (A t) x

private lemma hφ : ContDiff ℝ 2 (fun p : Time × Space 3 => φ p.1 p.2) := by
  unfold φ
  fun_prop

private lemma hA : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [A, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> fun_prop

private lemma laplacian_φ (t : Time) (x : Space 3) : Space.laplacian (φ t) x = 2 := by
  unfold φ
  rw [congrFun (Space.laplacian_eq_sum_snd_deriv _) x]
  simp only [Fin.sum_univ_three]
  have hd (i : Fin 3) : Space.deriv i (fun y : Space 3 => (y 0) ^ 2) =
      fun y => if i = 0 then 2 * y 0 else 0 := by
    funext y
    exact Space.deriv_component_sq y
  rw [hd 0, hd 1, hd 2]
  simp only [Fin.reduceEq, ↓reduceIte, Space.deriv_const, add_zero]
  rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 x)]
  simp [← Space.deriv_eq, Space.deriv_component_same]

private lemma lorenz (t : Time) (x : Space 3) :
    Space.div (A t) x + (2 ^ 2 : ℝ)⁻¹ * Time.deriv (fun s => φ s x) t = 0 := by
  simp [A, φ, Time.deriv, Space.div, Fin.sum_univ_three, EuclideanSpace.single,
    Space.deriv_component_sq]

private lemma laplacian_A (t : Time) (x : Space 3) :
    Space.laplacianVec (A t) x = EuclideanSpace.single 1 2 := by
  ext i
  fin_cases i
  · simp [A, Space.laplacianVec, EuclideanSpace.single, Space.laplacian,
      Space.div, Space.grad]
  · change Space.laplacian (fun y => (y 0) ^ 2) x = 2
    exact laplacian_φ t x
  · simp [A, Space.laplacianVec, EuclideanSpace.single, Space.laplacian,
      Space.div, Space.grad]

example : φ 0 (Space.basis 0) = 1 ∧ A 0 (Space.basis 0) ≠ A 0 0 := by
  constructor
  · norm_num [φ, Space.basis_apply]
  · intro h
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    norm_num [A, EuclideanSpace.single, Space.basis_apply, Pi.single_apply] at he

example (t : Time) (x : Space 3) :
    Space.div (B t) x = 0 ∧ Space.curl (E t) x = -Time.deriv (fun s => B s x) t := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ A hφ hA (fun _ _ => -6) (fun _ _ => EuclideanSpace.single 1 (-24))
  exact ⟨h.1 t x, h.2.1 t x⟩

example (t : Time) (x : Space 3) :
    Space.div (E t) x = -2 ∧
      (4 : ℝ) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
        EuclideanSpace.single 1 (-8) := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ A hφ hA (fun _ _ => -6) (fun _ _ => EuclideanSpace.single 1 (-24))
  have laws := h.2.2.1 lorenz t x
  have hdφ : Time.deriv (fun s => φ s x) = 0 := by
    funext s
    simp [φ]
  have hdA : Time.deriv (fun s => A s x) = 0 := by
    funext s
    simp [A]
  have scalar : Space.laplacian (φ t) x - (2 ^ 2 : ℝ)⁻¹ *
      Time.deriv (Time.deriv (fun s => φ s x)) t = -((-6 : ℝ) / 3) := by
    rw [hdφ]
    norm_num [laplacian_φ, Time.deriv]
  have vector : Space.laplacianVec (A t) x - (2 ^ 2 : ℝ)⁻¹ •
      Time.deriv (Time.deriv (fun s => A s x)) t =
        -(3 * 2 ^ 2 : ℝ)⁻¹ • EuclideanSpace.single 1 (-24) := by
    rw [hdA]
    ext i
    fin_cases i <;> norm_num [laplacian_A, Time.deriv, EuclideanSpace.single]
  constructor
  · have hs : Space.div (E t) x = (-6 : ℝ) / 3 := laws.1.mpr scalar
    norm_num at hs
    exact hs
  · have hv : (2 ^ 2 : ℝ) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
        (3 : ℝ)⁻¹ • EuclideanSpace.single 1 (-24) := laws.2.mpr vector
    have hr : (3 : ℝ)⁻¹ • (EuclideanSpace.single (1 : Fin 3) (-24) :
        EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 (-8) := by
      ext i
      fin_cases i <;> norm_num [EuclideanSpace.single]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, hr] using hv

private noncomputable def ψ (t : Time) (x : Space 3) : ℝ := t.val * x 0

example (t : Time) (x : Space 3) :
    Space.div (E t) x ≠ 0 ∧
      (4 : ℝ) • Space.curl (B t) x - Time.deriv (fun s => E s x) t ≠ 0 := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ A hφ hA (fun _ _ => 0) (fun _ _ => 0)
  have laws := h.2.2.1 lorenz t x
  have hdφ : Time.deriv (fun s => φ s x) = 0 := by
    funext s
    simp [φ]
  have hdA : Time.deriv (fun s => A s x) = 0 := by
    funext s
    simp [A]
  constructor
  · intro hz
    have hz' : Space.div (E t) x = (0 : ℝ) / 3 := by
      norm_num
      exact hz
    have hw := laws.1.mp hz'
    rw [hdφ] at hw
    norm_num [laplacian_φ, Time.deriv] at hw
  · intro hz
    have hz' : (2 ^ 2 : ℝ) • Space.curl (B t) x -
        Time.deriv (fun s => E s x) t = (3 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin 3)) := by
      norm_num
      exact hz
    have hw := laws.2.mp hz'
    rw [hdA] at hw
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hw
    norm_num [laplacian_A, Time.deriv, EuclideanSpace.single] at he

private noncomputable def χ (t : Time) (_ : Space 3) : ℝ := t.val ^ 2

private lemma hψ : ContDiff ℝ 3 (fun p : Time × Space 3 => ψ p.1 p.2) := by
  unfold ψ
  fun_prop

private lemma hχ : ContDiff ℝ 3 (fun p : Time × Space 3 => χ p.1 p.2) := by
  unfold χ
  fun_prop

private lemma deriv_ψ (t : Time) (x : Space 3) :
    Time.deriv (fun s => ψ s x) t = x 0 := by
  unfold ψ
  rw [Time.deriv_mul_const Time.val (x 0) (Time.val_differentiable t)]
  simp [Time.deriv_eq, Time.fderiv_val]

private lemma laplacian_ψ (t : Time) (x : Space 3) :
    Space.laplacian (ψ t) x = 0 := by
  have hd (i : Fin 3) : Space.deriv i (ψ t) =
      fun _ => t.val * (if i = 0 then 1 else 0) := by
    funext y
    unfold ψ
    rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 y)]
    simp [← Space.deriv_eq, Space.deriv_component]
  rw [congrFun (Space.laplacian_eq_sum_snd_deriv (ψ t)) x]
  simp [hd]

private lemma deriv_χ (t : Time) (x : Space 3) :
    Time.deriv (fun s => χ s x) t = 2 * t.val := by
  unfold χ
  rw [Time.deriv_eq, fderiv_fun_pow 2 (Time.val_differentiable t)]
  simp [Time.fderiv_val]

private lemma second_deriv_χ (t : Time) (x : Space 3) :
    Time.deriv (Time.deriv (fun s => χ s x)) t = 2 := by
  have hd : Time.deriv (fun s => χ s x) = fun s => 2 * s.val :=
    funext (fun s => deriv_χ s x)
  rw [hd, Time.deriv_eq, fderiv_const_mul (Time.val_differentiable t)]
  simp [Time.fderiv_val]

example :
    let φ' := fun t x => φ t x - Time.deriv (fun s => ψ s x) t
    let A' := fun t x => A t x + Space.grad (ψ t) x
    (∀ t x, -Space.grad (φ' t) x - Time.deriv (fun s => A' s x) t = E t x) ∧
    (∀ t x, Space.curl (A' t) x = B t x) ∧
    (∀ t x, Space.div (A' t) x + (2 ^ 2 : ℝ)⁻¹ *
      Time.deriv (fun s => φ' s x) t = 0) := by
  have h := (MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ A hφ hA (fun _ _ => -6)
    (fun _ _ => EuclideanSpace.single 1 (-24))).2.2.2 ψ hψ
  refine ⟨h.1, h.2.1, (h.2.2 lorenz).mpr ?_⟩
  intro t x
  have hd : Time.deriv (fun s => ψ s x) = fun _ => x 0 :=
    funext (fun s => deriv_ψ s x)
  simp [laplacian_ψ, hd]

example :
    let φ' := fun t x => φ t x - Time.deriv (fun s => χ s x) t
    let A' := fun t x => A t x + Space.grad (χ t) x
    (∀ t x, -Space.grad (φ' t) x - Time.deriv (fun s => A' s x) t = E t x) ∧
    (∀ t x, Space.curl (A' t) x = B t x) ∧
    ¬ (∀ t x, Space.div (A' t) x + (2 ^ 2 : ℝ)⁻¹ *
      Time.deriv (fun s => φ' s x) t = 0) := by
  have h := (MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ A hφ hA (fun _ _ => -6)
    (fun _ _ => EuclideanSpace.single 1 (-24))).2.2.2 χ hχ
  refine ⟨h.1, h.2.1, ?_⟩
  intro hl
  have hw := (h.2.2 lorenz).mp hl 0 0
  have hlap : Space.laplacian (χ 0) 0 = 0 := by
    change Space.laplacian (fun _ => (0 : Time).val ^ 2) 0 = 0
    simp [Space.laplacian, Space.grad_const]
  rw [second_deriv_χ, hlap] at hw
  norm_num at hw

private noncomputable def φ₂ (t : Time) (x : Space 3) : ℝ := 4 * t.val ^ 2 * x 0

private noncomputable def A₂ (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (-t.val * (x 0) ^ 2) + EuclideanSpace.single 1 (t.val ^ 2 * x 0)

private noncomputable def E₂ (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  -Space.grad (φ₂ t) x - Time.deriv (fun s => A₂ s x) t

private noncomputable def B₂ (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  Space.curl (A₂ t) x

private noncomputable def ρ₂ (_ : Time) (x : Space 3) : ℝ := 6 * x 0

private noncomputable def j₂ (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (24 * t.val) + EuclideanSpace.single 1 (6 * x 0)

private lemma hφ₂ : ContDiff ℝ 2 (fun p : Time × Space 3 => φ₂ p.1 p.2) := by
  unfold φ₂
  fun_prop

private lemma hA₂ : ContDiff ℝ 2 (fun p : Time × Space 3 => A₂ p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [A₂, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> fun_prop

private lemma cd_time_slice {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → Space 3 → M)
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2)) (x : Space 3) :
    ContDiff ℝ 2 (fun t => f t x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma deriv_φ₂ (t : Time) (x : Space 3) :
    Time.deriv (fun s => φ₂ s x) t = 8 * t.val * x 0 := by
  have h4 : Time.deriv (fun s => 4 * s.val ^ 2) t = 8 * t.val := by
    rw [Time.deriv_eq,
      fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun s => s.val ^ 2) t),
      fderiv_fun_pow 2 (Time.val_differentiable t)]
    simp [Time.fderiv_val]
    ring
  have hdiff : DifferentiableAt ℝ (fun s => 4 * s.val ^ 2) t :=
    ((Time.val_differentiable t).pow 2).const_mul 4
  unfold φ₂
  rw [Time.deriv_mul_const _ _ hdiff, h4]

private lemma second_φ₂ (t : Time) (x : Space 3) :
    Time.deriv (Time.deriv (fun s => φ₂ s x)) t = 8 * x 0 := by
  have hd : Time.deriv (fun s => φ₂ s x) = fun s => 8 * s.val * x 0 :=
    funext (fun s => deriv_φ₂ s x)
  have h8 : Time.deriv (fun s => 8 * s.val) t = 8 := by
    rw [Time.deriv_eq, fderiv_const_mul (Time.val_differentiable t)]
    simp [Time.fderiv_val]
  have hdiff : DifferentiableAt ℝ (fun s => 8 * s.val) t :=
    (Time.val_differentiable t).const_mul 8
  rw [hd, Time.deriv_mul_const _ _ hdiff, h8]

private lemma laplacian_φ₂ (t : Time) (x : Space 3) :
    Space.laplacian (φ₂ t) x = 0 := by
  have hd (i : Fin 3) : Space.deriv i (φ₂ t) =
      fun _ => 4 * t.val ^ 2 * (if i = 0 then 1 else 0) := by
    funext y
    unfold φ₂
    rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 y)]
    simp [← Space.deriv_eq, Space.deriv_component]
  rw [congrFun (Space.laplacian_eq_sum_snd_deriv (φ₂ t)) x]
  simp [hd]

private lemma div_A₂ (t : Time) (x : Space 3) :
    Space.div (A₂ t) x = -2 * t.val * x 0 := by
  have e0 : (fun y => (A₂ t y) 0) = fun y => -t.val * (y 0) ^ 2 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e1 : (fun y => (A₂ t y) 1) = fun y => t.val ^ 2 * y 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e2 : (fun y => (A₂ t y) 2) = fun _ => 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have d0 : Space.deriv 0 (fun y => (A₂ t y) 0) x = -t.val * (2 * x 0) := by
    rw [e0, Space.deriv_eq,
      fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) x)]
    simp [← Space.deriv_eq, Space.deriv_component_sq]
  have d1 : Space.deriv 1 (fun y => (A₂ t y) 1) x = 0 := by
    rw [e1, Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 x)]
    simp [← Space.deriv_eq, Space.deriv_component]
  have d2 : Space.deriv 2 (fun y => (A₂ t y) 2) x = 0 := by
    rw [e2, Space.deriv_const]
  unfold Space.div
  simp only [Fin.sum_univ_three, d0, d1, d2, add_zero]
  ring

private lemma lorenz₂ (t : Time) (x : Space 3) :
    Space.div (A₂ t) x + (2 ^ 2 : ℝ)⁻¹ * Time.deriv (fun s => φ₂ s x) t = 0 := by
  rw [div_A₂, deriv_φ₂]
  ring_nf

private lemma deriv_A₂_0 (s : Time) (x : Space 3) :
    Time.deriv (fun u => (A₂ u x) 0) s = -(x 0) ^ 2 := by
  have e0 : (fun u => (A₂ u x) 0) = fun u => -u.val * (x 0) ^ 2 := by
    funext u
    simp [A₂, EuclideanSpace.single]
  have hdiff : DifferentiableAt ℝ (fun u => -u.val) s := (Time.val_differentiable s).neg
  have hn : Time.deriv (fun u => -u.val) s = -1 := by
    show Time.deriv (-Time.val) s = -1
    rw [Time.deriv_neg]
    simp [Time.deriv_eq, Time.fderiv_val]
  rw [e0, Time.deriv_mul_const _ _ hdiff, hn]
  ring

private lemma deriv_A₂_1 (s : Time) (x : Space 3) :
    Time.deriv (fun u => (A₂ u x) 1) s = 2 * s.val * x 0 := by
  have e1 : (fun u => (A₂ u x) 1) = fun u => u.val ^ 2 * x 0 := by
    funext u
    simp [A₂, EuclideanSpace.single]
  have hsq : Time.deriv (fun u => u.val ^ 2) s = 2 * s.val := by
    rw [Time.deriv_eq, fderiv_fun_pow 2 (Time.val_differentiable s)]
    simp [Time.fderiv_val]
  have hdiff : DifferentiableAt ℝ (fun u => u.val ^ 2) s :=
    (Time.val_differentiable s).pow 2
  rw [e1, Time.deriv_mul_const _ _ hdiff, hsq]

private lemma deriv_A₂_2 (s : Time) (x : Space 3) :
    Time.deriv (fun u => (A₂ u x) 2) s = 0 := by
  have e2 : (fun u => (A₂ u x) 2) = fun _ => 0 := by
    funext u
    simp [A₂, EuclideanSpace.single]
  rw [e2, Time.deriv_const]

private lemma first_A₂ (x : Space 3) :
    Time.deriv (fun s => A₂ s x) = fun s =>
      EuclideanSpace.single 0 (-(x 0) ^ 2) + EuclideanSpace.single 1 (2 * s.val * x 0) := by
  have hF : Differentiable ℝ (fun s => A₂ s x) :=
    (cd_time_slice A₂ hA₂ x).differentiable (by norm_num)
  funext s
  ext i
  fin_cases i
  · rw [← Time.deriv_euclid hF s]
    show Time.deriv (fun u => (A₂ u x) 0) s = _
    rw [deriv_A₂_0]
    norm_num [PiLp.add_apply, EuclideanSpace.single]
  · rw [← Time.deriv_euclid hF s]
    show Time.deriv (fun u => (A₂ u x) 1) s = _
    rw [deriv_A₂_1]
    norm_num [PiLp.add_apply, EuclideanSpace.single]
  · rw [← Time.deriv_euclid hF s]
    show Time.deriv (fun u => (A₂ u x) 2) s = _
    rw [deriv_A₂_2]
    norm_num [PiLp.add_apply, EuclideanSpace.single]

private lemma second_A₂ (t : Time) (x : Space 3) :
    Time.deriv (Time.deriv (fun s => A₂ s x)) t =
      EuclideanSpace.single 1 (2 * x 0) := by
  have hF' : Differentiable ℝ (Time.deriv (fun s => A₂ s x)) :=
    Time.deriv_differentiable_of_contDiff_two _ (cd_time_slice A₂ hA₂ x)
  have g0 : (fun s => Time.deriv (fun u => A₂ u x) s 0) = fun _ => (-(x 0) ^ 2) := by
    funext s
    rw [first_A₂]
    norm_num [PiLp.add_apply, EuclideanSpace.single]
  have g1 : (fun s => Time.deriv (fun u => A₂ u x) s 1) = fun s => 2 * s.val * x 0 := by
    funext s
    rw [first_A₂]
    norm_num [PiLp.add_apply, EuclideanSpace.single]
  have g2 : (fun s => Time.deriv (fun u => A₂ u x) s 2) = fun _ => 0 := by
    funext s
    rw [first_A₂]
    norm_num [PiLp.add_apply, EuclideanSpace.single]
  have s0 : Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 0) t = 0 := by
    rw [g0, Time.deriv_const]
  have s1 : Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 1) t = 2 * x 0 := by
    rw [g1]
    have hdiff : DifferentiableAt ℝ (fun s => 2 * s.val) t :=
      (Time.val_differentiable t).const_mul 2
    have h2 : Time.deriv (fun s => 2 * s.val) t = 2 := by
      rw [Time.deriv_eq, fderiv_const_mul (Time.val_differentiable t)]
      simp [Time.fderiv_val]
    rw [Time.deriv_mul_const _ _ hdiff, h2]
  have s2 : Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 2) t = 0 := by
    rw [g2, Time.deriv_const]
  ext i
  fin_cases i
  · rw [← Time.deriv_euclid hF' t]
    show Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 0) t = _
    rw [s0]
    norm_num [EuclideanSpace.single]
  · rw [← Time.deriv_euclid hF' t]
    show Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 1) t = _
    rw [s1]
    norm_num [EuclideanSpace.single]
  · rw [← Time.deriv_euclid hF' t]
    show Time.deriv (fun s => Time.deriv (fun u => A₂ u x) s 2) t = _
    rw [s2]
    norm_num [EuclideanSpace.single]

private lemma laplacian_A₂ (t : Time) (x : Space 3) :
    Space.laplacianVec (A₂ t) x = EuclideanSpace.single 0 (-2 * t.val) := by
  have e0 : (fun y => (A₂ t y) 0) = fun y => -t.val * (y 0) ^ 2 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e1 : (fun y => (A₂ t y) 1) = fun y => t.val ^ 2 * y 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e2 : (fun y => (A₂ t y) 2) = fun _ => 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have c0 : Space.laplacian (fun y => -t.val * (y 0) ^ 2) x = -2 * t.val := by
    have hd0 : Space.deriv (0 : Fin 3) (fun y : Space 3 => -t.val * (y 0) ^ 2) =
        fun y : Space 3 => -t.val * (2 * y 0) := by
      funext y
      rw [Space.deriv_eq,
        fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) y)]
      simp [← Space.deriv_eq, Space.deriv_component_sq]
    have hd1 : Space.deriv (1 : Fin 3) (fun y : Space 3 => -t.val * (y 0) ^ 2) =
        fun _ => 0 := by
      funext y
      rw [Space.deriv_eq,
        fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) y)]
      simp [← Space.deriv_eq, Space.deriv_component_sq]
    have hd2 : Space.deriv (2 : Fin 3) (fun y : Space 3 => -t.val * (y 0) ^ 2) =
        fun _ => 0 := by
      funext y
      rw [Space.deriv_eq,
        fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) y)]
      simp [← Space.deriv_eq, Space.deriv_component_sq]
    have dd0 : Space.deriv 0 (fun y => -t.val * (2 * y 0)) x = -2 * t.val := by
      have hfn : (fun y : Space 3 => -t.val * (2 * y 0)) =
          fun y : Space 3 => (-2 * t.val) * y 0 := by
        funext y
        ring
      rw [hfn, Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 x)]
      simp [← Space.deriv_eq]
    rw [congrFun (Space.laplacian_eq_sum_snd_deriv _) x]
    simp only [Fin.sum_univ_three, hd0, hd1, hd2, dd0, Space.deriv_const, add_zero]
  have c1 : Space.laplacian (fun y => t.val ^ 2 * y 0) x = 0 := by
    have hd (i : Fin 3) : Space.deriv i (fun y => t.val ^ 2 * y 0) =
        fun _ => t.val ^ 2 * (if i = 0 then 1 else 0) := by
      funext y
      rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 y)]
      simp [← Space.deriv_eq, Space.deriv_component]
    rw [congrFun (Space.laplacian_eq_sum_snd_deriv _) x]
    simp [hd]
  have c2 : Space.laplacian (fun _ => (0 : ℝ)) x = 0 := by
    have e : ∀ i : Fin 3, Space.deriv i (fun _ => (0 : ℝ)) = fun _ => 0 :=
      fun i => funext (fun y => Space.deriv_const 0 i)
    rw [congrFun (Space.laplacian_eq_sum_snd_deriv _) x]
    simp only [Fin.sum_univ_three, e, Space.deriv_const, add_zero]
  ext i
  fin_cases i
  · show Space.laplacian (fun y => (A₂ t y) 0) x = _
    rw [e0, c0]
    norm_num [EuclideanSpace.single]
  · show Space.laplacian (fun y => (A₂ t y) 1) x = _
    rw [e1, c1]
    norm_num [EuclideanSpace.single]
  · show Space.laplacian (fun y => (A₂ t y) 2) x = _
    rw [e2, c2]
    norm_num [EuclideanSpace.single]

private lemma curl_A₂ (t : Time) (x : Space 3) :
    Space.curl (A₂ t) x = EuclideanSpace.single 2 (t.val ^ 2) := by
  have e0 : (fun y => (A₂ t y) 0) = fun y => -t.val * (y 0) ^ 2 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e1 : (fun y => (A₂ t y) 1) = fun y => t.val ^ 2 * y 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  have e2 : (fun y => (A₂ t y) 2) = fun _ => 0 := by
    funext y
    simp [A₂, EuclideanSpace.single]
  ext i
  fin_cases i
  · show Space.deriv 1 (fun y => (A₂ t y) 2) x -
        Space.deriv 2 (fun y => (A₂ t y) 1) x = _
    have z1 : Space.deriv 1 (fun _ => (0 : ℝ)) x = 0 := Space.deriv_const 0 1
    have z2 : Space.deriv 2 (fun y => t.val ^ 2 * y 0) x = 0 := by
      rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 x)]
      simp [← Space.deriv_eq, Space.deriv_component]
    rw [e2, e1, z1, z2]
    simp [EuclideanSpace.single]
  · show Space.deriv 2 (fun y => (A₂ t y) 0) x -
        Space.deriv 0 (fun y => (A₂ t y) 2) x = _
    have v0 : Space.deriv 2 (fun y => -t.val * (y 0) ^ 2) x = 0 := by
      rw [Space.deriv_eq,
        fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) x)]
      simp [← Space.deriv_eq, Space.deriv_component_sq]
    have v2 : Space.deriv 0 (fun _ => (0 : ℝ)) x = 0 := Space.deriv_const 0 0
    rw [e0, e2, v0, v2]
    simp [EuclideanSpace.single]
  · show Space.deriv 0 (fun y => (A₂ t y) 1) x -
        Space.deriv 1 (fun y => (A₂ t y) 0) x = _
    have w0 : Space.deriv 0 (fun y => t.val ^ 2 * y 0) x = t.val ^ 2 := by
      rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable 0 x)]
      simp [← Space.deriv_eq]
    have w1 : Space.deriv 1 (fun y => -t.val * (y 0) ^ 2) x = 0 := by
      rw [Space.deriv_eq,
        fderiv_const_mul (by fun_prop : DifferentiableAt ℝ (fun y : Space 3 => (y 0) ^ 2) x)]
      simp [← Space.deriv_eq, Space.deriv_component_sq]
    rw [e1, e0, w0, w1]
    simp [EuclideanSpace.single]

private lemma deriv_B₂ (t : Time) (x : Space 3) :
    Time.deriv (fun s => B₂ s x) t = EuclideanSpace.single 2 (2 * t.val) := by
  have hb : (fun s => B₂ s x) = fun s => EuclideanSpace.single 2 (s.val ^ 2) :=
    funext (fun s => curl_A₂ s x)
  have hG : Differentiable ℝ (fun s : Time =>
      (EuclideanSpace.single 2 (s.val ^ 2) : EuclideanSpace ℝ (Fin 3))) := by
    have hC : ContDiff ℝ 1 (fun s : Time =>
        (EuclideanSpace.single 2 (s.val ^ 2) : EuclideanSpace ℝ (Fin 3))) := by
      apply (contDiff_piLp 2).mpr
      intro i
      by_cases hi : i = 2
      · subst hi
        simpa [EuclideanSpace.single] using
          (by fun_prop : ContDiff ℝ 1 (fun s : Time => s.val ^ 2))
      · simpa [EuclideanSpace.single, hi] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : Time => (0 : ℝ)))
    exact hC.differentiable one_ne_zero
  rw [hb]
  ext i
  fin_cases i
  · rw [← Time.deriv_euclid hG t]
    show Time.deriv (fun s => (EuclideanSpace.single 2 (s.val ^ 2) :
      EuclideanSpace ℝ (Fin 3)) 0) t = _
    have g0 : (fun s : Time => (EuclideanSpace.single 2 (s.val ^ 2) :
        EuclideanSpace ℝ (Fin 3)) 0) = fun _ => 0 := by
      funext s
      simp [EuclideanSpace.single]
    rw [g0, Time.deriv_const]
    simp [EuclideanSpace.single]
  · rw [← Time.deriv_euclid hG t]
    show Time.deriv (fun s => (EuclideanSpace.single 2 (s.val ^ 2) :
      EuclideanSpace ℝ (Fin 3)) 1) t = _
    have g1 : (fun s : Time => (EuclideanSpace.single 2 (s.val ^ 2) :
        EuclideanSpace ℝ (Fin 3)) 1) = fun _ => 0 := by
      funext s
      simp [EuclideanSpace.single]
    rw [g1, Time.deriv_const]
    simp [EuclideanSpace.single]
  · rw [← Time.deriv_euclid hG t]
    show Time.deriv (fun s => (EuclideanSpace.single 2 (s.val ^ 2) :
      EuclideanSpace ℝ (Fin 3)) 2) t = _
    have g2 : (fun s : Time => (EuclideanSpace.single 2 (s.val ^ 2) :
        EuclideanSpace ℝ (Fin 3)) 2) = fun s : Time => s.val ^ 2 := by
      funext s
      simp [EuclideanSpace.single]
    have hsq : Time.deriv (fun s => s.val ^ 2) t = 2 * t.val := by
      rw [Time.deriv_eq, fderiv_fun_pow 2 (Time.val_differentiable t)]
      simp [Time.fderiv_val]
    rw [g2, hsq]
    simp [EuclideanSpace.single]

example : φ₂ ⟨1⟩ (Space.basis 0) = 4 ∧ A₂ ⟨1⟩ (Space.basis 0) ≠ 0 := by
  have hv : Time.val (⟨1⟩ : Time) = 1 := rfl
  constructor
  · norm_num [φ₂, hv, Space.basis_apply]
  · intro h
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    norm_num [A₂, hv, EuclideanSpace.single, Space.basis_apply] at he

example (t : Time) (x : Space 3) :
    Space.div (B₂ t) x = 0 ∧ Space.curl (E₂ t) x = -Time.deriv (fun s => B₂ s x) t := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ₂ A₂ hφ₂ hA₂ ρ₂ j₂
  exact ⟨h.1 t x, h.2.1 t x⟩

example (x : Space 3) : Time.deriv (fun s => B₂ s x) ⟨1⟩ ≠ 0 := by
  have hv : Time.val (⟨1⟩ : Time) = 1 := rfl
  rw [deriv_B₂, hv]
  intro h
  have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  norm_num [EuclideanSpace.single] at he

example (t : Time) (x : Space 3) : Space.div (E₂ t) x = 2 * x 0 := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ₂ A₂ hφ₂ hA₂ ρ₂ j₂
  have laws := h.2.2.1 lorenz₂ t x
  have scalar : Space.laplacian (φ₂ t) x - (2 ^ 2 : ℝ)⁻¹ *
      Time.deriv (Time.deriv (fun s => φ₂ s x)) t = -((6 * x 0) / 3) := by
    rw [laplacian_φ₂, second_φ₂]
    ring_nf
  have hs : Space.div (E₂ t) x = ρ₂ t x / 3 := laws.1.mpr scalar
  simp only [ρ₂] at hs
  ring_nf at hs ⊢
  exact hs

example (t : Time) (x : Space 3) :
    (4 : ℝ) • Space.curl (B₂ t) x - Time.deriv (fun s => E₂ s x) t =
      EuclideanSpace.single 0 (8 * t.val) + EuclideanSpace.single 1 (2 * x 0) := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ₂ A₂ hφ₂ hA₂ ρ₂ j₂
  have laws := h.2.2.1 lorenz₂ t x
  have vector : Space.laplacianVec (A₂ t) x - (2 ^ 2 : ℝ)⁻¹ •
      Time.deriv (Time.deriv (fun s => A₂ s x)) t =
        -(3 * 2 ^ 2 : ℝ)⁻¹ • j₂ t x := by
    ext i
    fin_cases i <;> norm_num [laplacian_A₂, second_A₂, j₂, EuclideanSpace.single] <;> ring
  have hv : (2 ^ 2 : ℝ) • Space.curl (B₂ t) x - Time.deriv (fun s => E₂ s x) t =
      (3 : ℝ)⁻¹ • j₂ t x := laws.2.mpr vector
  have hr : (3 : ℝ)⁻¹ • j₂ t x =
      EuclideanSpace.single 0 (8 * t.val) + EuclideanSpace.single 1 (2 * x 0) := by
    ext i
    fin_cases i <;> norm_num [j₂, EuclideanSpace.single] <;> ring
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, hr] using hv

example (t : Time) : Time.deriv (Time.deriv (fun s => φ₂ s (Space.basis 0))) t = 8 := by
  rw [second_φ₂]
  norm_num [Space.basis_apply]

example (t : Time) :
    Time.deriv (Time.deriv (fun s => A₂ s (Space.basis 0))) t ≠ 0 := by
  rw [second_A₂]
  intro h
  have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  norm_num [EuclideanSpace.single, Space.basis_apply] at he

example (t : Time) : Space.div (E₂ t) (Space.basis 0) ≠ 0 := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ₂ A₂ hφ₂ hA₂ (fun _ _ => 0) (fun _ _ => 0)
  have laws := h.2.2.1 lorenz₂ t (Space.basis 0)
  intro hz
  have hz' : Space.div (E₂ t) (Space.basis 0) = (0 : ℝ) / 3 := by
    norm_num
    exact hz
  have hw := laws.1.mp hz'
  rw [laplacian_φ₂, second_φ₂] at hw
  norm_num [Space.basis_apply] at hw

example (t : Time) :
    (4 : ℝ) • Space.curl (B₂ t) (Space.basis 0) -
      Time.deriv (fun s => E₂ s (Space.basis 0)) t ≠ 0 := by
  have h := MathlibExt.Physics.maxwell_lorenzGauge_waveEquations 2 3 (by norm_num)
    (by norm_num) φ₂ A₂ hφ₂ hA₂ (fun _ _ => 0) (fun _ _ => 0)
  have laws := h.2.2.1 lorenz₂ t (Space.basis 0)
  intro hz
  have hz' : (2 ^ 2 : ℝ) • Space.curl (B₂ t) (Space.basis 0) -
      Time.deriv (fun s => E₂ s (Space.basis 0)) t =
        (3 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin 3)) := by
    norm_num
    exact hz
  have hw := laws.2.mp hz'
  rw [laplacian_A₂, second_A₂] at hw
  have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hw
  norm_num [EuclideanSpace.single, Space.basis_apply] at he

end MathlibExtTest.Physics.MaxwellLorenzGauge
