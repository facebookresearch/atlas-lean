/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpOrder
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-quadratic elliptic optimal control

A weak Dirichlet state driven by a bounded multiplier of an `L²` control gives a
bounded linear control-to-state operator. A positive quadratic penalty makes the
minimizer unique. With box constraints its optimality condition is the almost
everywhere projection of the scaled coefficient times the adjoint state.

## References

* S. Volkwein, *Optimal Control of Elliptic Partial Differential Equations*,
  University of Konstanz lecture notes, Chapters 2 and 3.
  <https://www.math.uni-konstanz.de/numerik/personen/volkwein/teaching/Optimal-Control-EPDEs.pdf>
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.EllipticOptimalControl

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def cost (S : H →L[ℝ] H) (desired : H) (lam : ℝ) (u : H) : ℝ :=
  ‖S u - desired‖ ^ 2 / 2 + lam * ‖u‖ ^ 2 / 2

private theorem cost_difference (S : H →L[ℝ] H) (desired : H) (lam : ℝ) (u v : H) :
    cost S desired lam v - cost S desired lam u =
      ⟪S u - desired, S (v - u)⟫ + lam * ⟪u, v - u⟫ +
        (‖S (v - u)‖ ^ 2 + lam * ‖v - u‖ ^ 2) / 2 := by
  have h₁ : S v - desired = (S u - desired) + S (v - u) := by
    rw [map_sub]
    abel
  have h₂ : v = u + (v - u) := by abel
  have hn : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫ + ‖v - u‖ ^ 2 :=
    (congrArg (fun w : H => ‖w‖ ^ 2) h₂).trans (norm_add_sq_real u (v - u))
  unfold cost
  rw [h₁, norm_add_sq_real, hn]
  ring

private theorem isMinOn_cost_iff (S : H →L[ℝ] H) (desired : H) {lam : ℝ} (hlam : 0 < lam)
    {K : Set H} (hK : Convex ℝ K) {u : H} (hu : u ∈ K) :
    IsMinOn (cost S desired lam) K u ↔
      ∀ v ∈ K, 0 ≤ ⟪S u - desired, S (v - u)⟫ + lam * ⟪u, v - u⟫ := by
  constructor
  · intro h v hv
    by_contra! hneg
    let a := ⟪S u - desired, S (v - u)⟫ + lam * ⟪u, v - u⟫
    let b := ‖S (v - u)‖ ^ 2 + lam * ‖v - u‖ ^ 2
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have ha : a < 0 := hneg
    let t := min 1 (-a / (b + 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by linarith))
    have ht₁ : t ≤ 1 := min_le_left _ _
    have htb : t * (b + 1) ≤ -a :=
      (le_div_iff₀ (by linarith : 0 < b + 1)).mp (min_le_right _ _)
    have hw : u + t • (v - u) ∈ K := by
      have hz := hK hu hv (a := 1 - t) (b := t) (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
      rw [sub_smul, one_smul] at hz
      rw [smul_sub]
      convert hz using 1
      abel
    have hsub : u + t • (v - u) - u = t • (v - u) := by abel
    have hx := cost_difference S desired lam u (u + t • (v - u))
    rw [hsub, map_smul, real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht] at hx
    have hg : cost S desired lam (u + t • (v - u)) - cost S desired lam u =
        t * (a + t * b / 2) := by rw [hx]; dsimp [a, b]; ring
    have htneg : a + t * b / 2 < 0 := by nlinarith only [ha, ht, htb]
    have hwneg := mul_neg_of_pos_of_neg ht htneg
    have hwle : cost S desired lam u ≤ cost S desired lam (u + t • (v - u)) := h hw
    have hwlt : cost S desired lam (u + t • (v - u)) - cost S desired lam u < 0 := by
      rw [hg]
      exact hwneg
    exact (not_lt_of_ge (sub_nonneg.mpr hwle)) hwlt
  · intro h v hv
    change cost S desired lam u ≤ cost S desired lam v
    apply sub_nonneg.mp
    rw [cost_difference]
    have hq : 0 ≤ (‖S (v - u)‖ ^ 2 + lam * ‖v - u‖ ^ 2) / 2 := by positivity
    exact add_nonneg (h v hv) hq

private theorem eq_of_minimizes_cost (S : H →L[ℝ] H) (desired : H) {lam : ℝ} (hlam : 0 < lam)
    {K : Set H} (hK : Convex ℝ K) {u v : H} (hu : u ∈ K) (hv : v ∈ K)
    (hu' : IsMinOn (cost S desired lam) K u) (hv' : IsMinOn (cost S desired lam) K v) : u = v := by
  have hVI := (isMinOn_cost_iff S desired hlam hK hu).1 hu' v hv
  have hq := cost_difference S desired lam u v
  have hEq : cost S desired lam u = cost S desired lam v := le_antisymm (hu' hv) (hv' hu)
  by_contra hne
  have hp : 0 < lam * ‖v - u‖ ^ 2 :=
    mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))))
  linarith only [hEq, hq, hVI, hp, sq_nonneg ‖S (v - u)‖]

variable [CompleteSpace H]

private theorem existsUnique_minimizes_cost (S : H →L[ℝ] H) (desired : H)
    {lam : ℝ} (hlam : 0 < lam) {K : Set H} (hKn : K.Nonempty) (hKc : IsClosed K)
    (hKv : Convex ℝ K) : ∃! u, u ∈ K ∧ IsMinOn (cost S desired lam) K u := by
  let ρ := Real.sqrt lam
  have hρ : 0 < ρ := Real.sqrt_pos.2 hlam
  let Q := WithLp 2 (H × H)
  let toProd := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let A : H →L[ℝ] Q := toProd.symm.toContinuousLinearMap.comp
    (S.prod (ρ • ContinuousLinearMap.id ℝ H))
  let recover : Q →L[ℝ] H := ρ⁻¹ • WithLp.sndL 2 ℝ H H
  have hrecover (u : H) : recover (A u) = u := by
    change ρ⁻¹ • (ρ • u) = u
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  let C := A '' K
  have hCc : IsClosed C := by
    have hdesc : C = {z : Q | A (recover z) = z} ∩ recover ⁻¹' K := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, ?_⟩
        · change A (recover (A v)) = A v
          rw [hrecover v]
        · change recover (A v) ∈ K
          rwa [hrecover v]
      · intro hz
        exact ⟨recover z, hz.2, hz.1⟩
    rw [hdesc]
    exact (isClosed_eq (A.continuous.comp recover.continuous) continuous_id).inter
      (hKc.preimage recover.continuous)
  have hCv : Convex ℝ C := hKv.linear_image (A : H →ₗ[ℝ] Q)
  let w : Q := WithLp.toLp 2 (desired, 0)
  obtain ⟨q, hq, hqmin⟩ := exists_norm_eq_iInf_of_complete_convex (hKn.image A) hCc.isComplete hCv w
  obtain ⟨u, hu, rfl⟩ := hq
  have hn (v : H) : ‖w - A v‖ ^ 2 = 2 * cost S desired lam v := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖desired - S v‖ ^ 2 + ‖0 - ρ • v‖ ^ 2 = _
    rw [norm_sub_rev desired, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      mul_pow, Real.sq_sqrt hlam.le]
    unfold cost
    ring
  have hbelow : BddBelow (Set.range (fun z : C => ‖w - (z : Q)‖)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg (w - (z : Q))
  have hum : IsMinOn (cost S desired lam) K u := by
    intro v hv
    change cost S desired lam u ≤ cost S desired lam v
    have hi : ‖w - A u‖ ≤ ‖w - A v‖ := by
      rw [hqmin]
      exact ciInf_le hbelow (⟨A v, ⟨v, hv, rfl⟩⟩ : C)
    have hh : 2 * cost S desired lam u ≤ 2 * cost S desired lam v := by
      simpa only [← hn] using pow_le_pow_left₀ (norm_nonneg _) hi 2
    linarith only [hh]
  refine ⟨u, ⟨hu, hum⟩, ?_⟩
  rintro v ⟨hv, hvm⟩
  exact eq_of_minimizes_cost S desired hlam hKv hv hu hvm hum

end Hilbert

section Boxes

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "V" => Lp ℝ 2 μ

private theorem convex_box (a b : V) : Convex ℝ (Icc a b) := by
  intro u hu v hv s t hs ht hst
  have hrep : ((s • u + t • v : V) : X → ℝ) =ᵐ[μ] fun x => s * u x + t * v x := by
    filter_upwards [Lp.coeFn_add (s • u) (t • v), Lp.coeFn_smul s u, Lp.coeFn_smul t v]
      with x h₀ h₁ h₂
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁, h₂] using h₀
  constructor
  · apply (Lp.coeFn_le _ _).1
    filter_upwards [(Lp.coeFn_le _ _).2 hu.1, (Lp.coeFn_le _ _).2 hv.1, hrep] with x hx hy hr
    have h := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    simpa only [← add_mul, hst, one_mul, ← hr] using h
  · apply (Lp.coeFn_le _ _).1
    filter_upwards [(Lp.coeFn_le _ _).2 hu.2, (Lp.coeFn_le _ _).2 hv.2, hrep] with x hx hy hr
    have h := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    simpa only [← add_mul, hst, one_mul, ← hr] using h

private def boxProjection (a b t : V) : V := b ⊓ (a ⊔ t)

private theorem boxProjection_mem {a b : V} (hab : a ≤ b) (t : V) :
    boxProjection a b t ∈ Icc a b := ⟨le_inf hab le_sup_left, inf_le_left⟩

private theorem boxProjection_ae (a b t : V) :
    (boxProjection a b t : X → ℝ) =ᵐ[μ] fun x => min (b x) (max (a x) (t x)) := by
  filter_upwards [Lp.coeFn_inf b (a ⊔ t), Lp.coeFn_sup a t] with x hx hy
  change boxProjection a b t x = min (b x) ((a ⊔ t) x) at hx
  change (a ⊔ t) x = max (a x) (t x) at hy
  rw [hx, hy]

private theorem clamp_mul_nonneg {a b t v : ℝ} (ha : a ≤ v) (hb : v ≤ b) :
    0 ≤ (min b (max a t) - t) * (v - min b (max a t)) := by
  by_cases h₁ : t ≤ a
  · rw [max_eq_left h₁, min_eq_right (ha.trans hb)]
    exact mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr ha)
  · rw [max_eq_right (le_of_not_ge h₁)]
    by_cases h₂ : b ≤ t
    · rw [min_eq_left h₂]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₂) (sub_nonpos.mpr hb)
    · rw [min_eq_right (le_of_not_ge h₂), sub_self, zero_mul]

private theorem boxProjection_vi {a b : V} (t : V) {v : V} (hv : v ∈ Icc a b) :
    0 ≤ ⟪boxProjection a b t - t, v - boxProjection a b t⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_le _ _).2 hv.1, (Lp.coeFn_le _ _).2 hv.2,
    boxProjection_ae a b t, Lp.coeFn_sub (boxProjection a b t) t,
    Lp.coeFn_sub v (boxProjection a b t)] with x ha hb hc h₁ h₂
  change (0 : ℝ) ≤ _
  simpa only [Real.inner_apply, Pi.sub_apply, h₁, h₂, hc] using clamp_mul_nonneg (t := t x) ha hb

private theorem boxProjection_eq_of_vi {a b u : V} (hab : a ≤ b) (t : V) (hu : u ∈ Icc a b)
    (h : ∀ v ∈ Icc a b, 0 ≤ ⟪u - t, v - u⟫) : u = boxProjection a b t := by
  let w := boxProjection a b t
  have h₁ := h w (boxProjection_mem hab t)
  rw [← neg_sub u w, inner_neg_right] at h₁
  have h₂ := boxProjection_vi t hu
  have hh : ⟪u - t, u - w⟫ - ⟪w - t, u - w⟫ ≤ 0 := by linarith only [h₁, h₂]
  have hd : (u - t) - (w - t) = u - w := by abel
  rw [← inner_sub_left, hd, real_inner_self_eq_norm_sq] at hh
  have hn : ‖u - w‖ ^ 2 = 0 := le_antisymm hh (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn))

private noncomputable def coefficientMultiplier (β : Lp ℝ ⊤ μ) : V →L[ℝ] V :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 β

private theorem coefficientMultiplier_ae (β : Lp ℝ ⊤ μ) (u : V) :
    (coefficientMultiplier β u : X → ℝ) =ᵐ[μ] fun x => β x * u x := by
  exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder β u

private theorem coefficientMultiplier_inner (β : Lp ℝ ⊤ μ) (u v : V) :
    ⟪coefficientMultiplier β u, v⟫ = ⟪u, coefficientMultiplier β v⟫ := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientMultiplier_ae β u, coefficientMultiplier_ae β v] with x hu hv
  change coefficientMultiplier β u x = β x * u x at hu
  change coefficientMultiplier β v x = β x * v x at hv
  change inner ℝ (coefficientMultiplier β u x) (v x) = inner ℝ (u x) (coefficientMultiplier β v x)
  rw [Real.inner_apply, Real.inner_apply, hu, hv]
  ring

end Boxes

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {U : Set (E n)}

local notation "L²" => Lp ℝ 2 (volume.restrict U)
local notation "L∞" => Lp ℝ ⊤ (volume.restrict U)

/-- The control-to-state map for `-Δy = β u` with homogeneous Dirichlet data. -/
noncomputable def controlToState (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) : L² →L[ℝ] L² :=
  (poissonSolutionOperator hn hU hb).comp (coefficientMultiplier β)

/-- If the coefficient equals one almost everywhere, the control-to-state map applies the
homogeneous Dirichlet Poisson solution operator directly to the control. -/
theorem controlToState_apply_of_ae_eq_one (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (hβ : (β : E n → ℝ) =ᵐ[volume.restrict U] fun _ => 1) (u : L²) :
    controlToState hn hU hb β u = poissonSolutionOperator hn hU hb u := by
  have hmul : coefficientMultiplier β u = u := by
    apply Lp.ext
    filter_upwards [coefficientMultiplier_ae β u, hβ] with x hx hβx
    exact hx.trans (by rw [hβx, one_mul])
  simp only [controlToState, ContinuousLinearMap.comp_apply, hmul]

/-- For a control `u`, the adjoint state is the weak solution of
`-Δp = desired - S u` with homogeneous Dirichlet data, where `S` is the control-to-state map. -/
noncomputable def adjointState (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired u : L²) : L² :=
  poissonSolutionOperator hn hU hb (desired - controlToState hn hU hb β u)

/-- The adjoint is obtained by solving the Dirichlet Poisson problem with the desired state
minus the state induced by the control as its load. -/
theorem adjointState_apply (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired u : L²) :
    adjointState hn hU hb β desired u =
      poissonSolutionOperator hn hU hb (desired - controlToState hn hU hb β u) := by
  simp only [adjointState]

/-- For a control `u`, desired state `desired`, and penalty `lam`, the tracking cost is
`‖S u - desired‖ ^ 2 / 2 + lam * ‖u‖ ^ 2 / 2`, where `S` is the control-to-state map. -/
noncomputable def trackingCost (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired : L²) (lam : ℝ) (u : L²) : ℝ :=
  cost (controlToState hn hU hb β) desired lam u

/-- The tracking cost is half the squared distance from the state to the desired state,
plus half the penalty times the squared norm of the control. -/
theorem trackingCost_apply (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired : L²) (lam : ℝ) (u : L²) :
    trackingCost hn hU hb β desired lam u =
      ‖controlToState hn hU hb β u - desired‖ ^ 2 / 2 + lam * ‖u‖ ^ 2 / 2 := by
  simp only [trackingCost, cost]

private theorem weakSolution_congr_load {f g y : E n → ℝ}
    (hfg : f =ᵐ[volume.restrict U] g) (hy : IsWeakSolutionOn U laplacianCoeff 0 0 f y) :
    IsWeakSolutionOn U laplacianCoeff 0 0 g y := by
  obtain ⟨hL, D, hD, htest⟩ := hy
  refine ⟨hL, D, hD, fun φ hφ => (htest φ hφ).trans ?_⟩
  apply integral_congr_ae
  exact hfg.mono fun x hx => congrArg (fun z : ℝ => z * φ x) hx

private theorem state_spec (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (u : L²) :
    MemH10On U (controlToState hn hU hb β u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => β x * u x) (controlToState hn hU hb β u) := by
  have h := poissonSolutionOperator_spec hn hU hb (coefficientMultiplier β u)
  exact ⟨h.1, weakSolution_congr_load (coefficientMultiplier_ae β u) h.2⟩

private theorem adjoint_spec (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired u : L²) :
    MemH10On U (adjointState hn hU hb β desired u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => desired x - controlToState hn hU hb β u x)
        (adjointState hn hU hb β desired u) := by
  let y := controlToState hn hU hb β u
  have h := poissonSolutionOperator_spec hn hU hb (desired - y)
  exact ⟨h.1, weakSolution_congr_load (Lp.coeFn_sub desired y) h.2⟩

private theorem reduced_gradient_pair (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired u d : L²) {lam : ℝ} (hlam : 0 < lam) :
    let S := controlToState hn hU hb β
    let p := adjointState hn hU hb β desired u
    ⟪S u - desired, S d⟫ + lam * ⟪u, d⟫ = lam * ⟪u - lam⁻¹ • coefficientMultiplier β p, d⟫ := by
  let S := controlToState hn hU hb β
  let p := adjointState hn hU hb β desired u
  let G := poissonSolutionOperator hn hU hb
  change ⟪S u - desired, S d⟫ + lam * ⟪u, d⟫ = lam * ⟪u - lam⁻¹ • coefficientMultiplier β p, d⟫
  have hp : ⟪desired - S u, S d⟫ = ⟪coefficientMultiplier β p, d⟫ :=
    calc
      ⟪desired - S u, S d⟫ = ⟪p, coefficientMultiplier β d⟫ :=
        (poissonSolutionOperator_inner hn hU hb (desired - S u) (coefficientMultiplier β d)).symm
      _ = _ := (coefficientMultiplier_inner β p d).symm
  have hs : S u - desired = -(desired - S u) := by abel
  rw [hs, inner_neg_left, hp, inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hlam.ne', one_mul]
  ring

private theorem scaled_load_ae (β : L∞) {lam : ℝ} (p : L²) :
    ((lam⁻¹ • coefficientMultiplier β p : L²) : E n → ℝ) =ᵐ[volume.restrict U]
      fun x => β x * p x / lam := by
  filter_upwards [Lp.coeFn_smul lam⁻¹ (coefficientMultiplier β p), coefficientMultiplier_ae β p]
    with x h₁ h₂
  simp only [Pi.smul_apply, smul_eq_mul, h₂, div_eq_mul_inv] at h₁ ⊢
  simpa only [mul_comm lam⁻¹] using h₁

/-- **Optimality system for linear-quadratic elliptic control.** On a bounded open subset of
positive-dimensional Euclidean space, let `β` be a real `L∞` coefficient and let the box be
specified by ordered `L²` bounds. The state solves `-Δy = β u` and the adjoint solves
`-Δp = desired - y`, both with homogeneous Dirichlet data. For `lam > 0`, the box-constrained
minimizer is unique; an admissible control is optimal exactly when it is the pointwise clamp
of `β p / lam`. The unconstrained minimizer is also unique and equals `β p / lam` almost everywhere;
substitution gives its weak state equation `-Δy = β² p / lam`. -/
theorem elliptic_optimality_system (hn : 0 < n) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (β : L∞) (desired a b : L²) (hab : a ≤ b) {lam : ℝ} (hlam : 0 < lam) :
    let S := controlToState hn hU hb β
    let P := adjointState hn hU hb β desired
    let J := trackingCost hn hU hb β desired lam
    (∀ u : L², MemH10On U (S u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => β x * u x) (S u) ∧
      MemH10On U (P u) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => desired x - S u x) (P u)) ∧
    (∃! u : L², u ∈ Icc a b ∧ IsMinOn J (Icc a b) u) ∧
    (∀ u ∈ Icc a b, IsMinOn J (Icc a b) u ↔
      ((u : L²) : E n → ℝ) =ᵐ[volume.restrict U]
        fun x => min (b x) (max (a x) (β x * P u x / lam))) ∧
    (∃! u : L², IsMinOn J univ u) ∧
    (∀ u : L², IsMinOn J univ u →
      ((u : L²) : E n → ℝ) =ᵐ[volume.restrict U] (fun x => β x * P u x / lam) ∧
      IsWeakSolutionOn U laplacianCoeff 0 0 (fun x => (β x) ^ 2 * P u x / lam) (S u)) := by
  dsimp only
  let S := controlToState hn hU hb β
  let P := adjointState hn hU hb β desired
  let J := trackingCost hn hU hb β desired lam
  refine ⟨fun u => ⟨(state_spec hn hU hb β u).1, (state_spec hn hU hb β u).2,
    (adjoint_spec hn hU hb β desired u).1, (adjoint_spec hn hU hb β desired u).2⟩, ?_, ?_, ?_, ?_⟩
  · exact existsUnique_minimizes_cost S desired hlam ⟨a, le_rfl, hab⟩ isClosed_Icc (convex_box a b)
  · intro u hu
    let w : L² := lam⁻¹ • coefficientMultiplier β (P u)
    have hw := scaled_load_ae (lam := lam) β (P u)
    change IsMinOn (cost S desired lam) (Icc a b) u ↔ _
    rw [isMinOn_cost_iff S desired hlam (convex_box a b) hu]
    have hclamp : (boxProjection a b w : E n → ℝ) =ᵐ[volume.restrict U]
        fun x => min (b x) (max (a x) (β x * P u x / lam)) := by
      filter_upwards [boxProjection_ae a b w, hw] with x h₁ h₂
      rw [h₁, h₂]
    constructor
    · intro h
      have e : u = boxProjection a b w := boxProjection_eq_of_vi hab w hu fun v hv => by
        have hp := h v hv
        rw [reduced_gradient_pair hn hU hb β desired u (v - u) hlam] at hp
        exact nonneg_of_mul_nonneg_right hp hlam
      exact e ▸ hclamp
    · intro h v hv
      have e : u = boxProjection a b w := Lp.ext (h.trans hclamp.symm)
      rw [reduced_gradient_pair hn hU hb β desired u (v - u) hlam]
      change 0 ≤ lam * ⟪u - w, v - u⟫
      rw [e]
      exact mul_nonneg hlam.le (boxProjection_vi w hv)
  · obtain ⟨u, hu, huniq⟩ := existsUnique_minimizes_cost S desired hlam
      Set.univ_nonempty isClosed_univ convex_univ
    exact ⟨u, hu.2, fun v hv => huniq v ⟨mem_univ _, hv⟩⟩
  · intro u hu
    let w : L² := lam⁻¹ • coefficientMultiplier β (P u)
    have hu' : IsMinOn (cost S desired lam) univ u := hu
    have v := (isMinOn_cost_iff S desired hlam convex_univ (mem_univ u)).1 hu' w (mem_univ w)
    rw [reduced_gradient_pair hn hU hb β desired u (w - u) hlam] at v
    change 0 ≤ lam * ⟪u - w, w - u⟫ at v
    have hv := nonneg_of_mul_nonneg_right v hlam
    rw [← neg_sub u w, inner_neg_right, real_inner_self_eq_norm_sq] at hv
    have hn' : ‖u - w‖ ^ 2 = 0 := le_antisymm (neg_nonneg.mp hv) (sq_nonneg _)
    have e : u = w := sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn'))
    have he : (u : E n → ℝ) = (w : E n → ℝ) := congrArg (fun f : L² => (f : E n → ℝ)) e
    have hw : (u : E n → ℝ) =ᵐ[volume.restrict U] fun x => β x * P u x / lam :=
      (Filter.EventuallyEq.of_eq he).trans (scaled_load_ae (lam := lam) β (P u))
    refine ⟨hw, weakSolution_congr_load ?_ (state_spec hn hU hb β u).2⟩
    filter_upwards [hw] with x hx
    rw [hx, div_eq_mul_inv, div_eq_mul_inv]
    ring

end MathlibExt.Analysis.PDE.EllipticOptimalControl
