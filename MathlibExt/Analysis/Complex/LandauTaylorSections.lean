/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.CircleAverage
import MathlibExt.Analysis.Complex.EnestromKakeya
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Landau's sharp bounds for Taylor sections

The square of the truncated binomial series for $(1-z)^{-1/2}$ has all its low coefficients
equal to one. Its reversed polynomial gives both the norm of the circle kernel and an extremizer.
-/

public noncomputable section
namespace Complex.Landau
open Finset Polynomial Metric Real MeasureTheory Filter
open scoped ComplexConjugate Topology

private def c (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k
private def sectionPoly (n : ℕ) (a : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), Polynomial.C (a k) * X ^ k
private def p (n : ℕ) := sectionPoly n (fun k ↦ (c k : ℂ))
private def rev (n : ℕ) := sectionPoly n (fun k ↦ (c (n - k) : ℂ))
private def G (n : ℕ) := ∑ k ∈ range (n + 1), c k ^ 2
private def taylor (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℂ)
private abbrev D := ball (0 : ℂ) 1
private abbrev B := closedBall (0 : ℂ) 1

private lemma c_pos (k : ℕ) : 0 < c k := by
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

private lemma rec_c (k : ℕ) : 2 * ((k : ℝ) + 1) * c (k + 1) = (2 * k + 1) * c k := by
  have e := Nat.succ_mul_centralBinom_succ k
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * Nat.centralBinom k := by exact_mod_cast e
  dsimp [c]; rw [pow_succ]; field_simp; nlinarith only [h]

private lemma c_lt (k : ℕ) : c (k + 1) < c k := by
  by_contra! h
  have e := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * ((k : ℝ) + 1))
  rw [rec_c] at e; linarith only [e, c_pos k]

private lemma section_coeff (n : ℕ) (a : ℕ → ℂ) {k : ℕ} (hk : k ≤ n) :
    (sectionPoly n a).coeff k = a k := by
  classical
  simp [sectionPoly, mem_range.mpr (Nat.lt_succ_of_le hk)]

private lemma section_eval (n : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    (sectionPoly n a).eval z = ∑ k ∈ range (n + 1), a k * z ^ k := by
  simp [sectionPoly, eval_finsetSum]

private lemma err_coeff (q : ℂ[X]) (k : ℕ) :
    (((1 - X) * q.derivative).coeff k) =
      ((k : ℂ) + 1) * q.coeff (k + 1) - k * q.coeff k := by
  cases k with
  | zero => simp [sub_mul, coeff_derivative]
  | succ k =>
    simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma square_coeff (n : ℕ) {k : ℕ} (hk : k ≤ n) : ((p n) ^ 2).coeff k = 1 := by
  let P := p n
  let E : ℂ[X] := Polynomial.C 2 * ((1 - X) * P.derivative) - P
  have ez (j : ℕ) (hj : j < n) : E.coeff j = 0 := by
    have h : 2 * ((j : ℂ) + 1) * (c (j + 1) : ℂ) = (2 * j + 1) * (c j : ℂ) := by
      exact_mod_cast rec_c j
    simp only [E, coeff_sub, coeff_C_mul, err_coeff, P, p, section_coeff _ _ hj.le,
      section_coeff _ _ (Nat.succ_le_of_lt hj)]; linear_combination h
  have de : (1 - X) * (P ^ 2).derivative - P ^ 2 = P * E := by
    simp [E, pow_two, derivative_mul, Polynomial.C_ofNat]; ring
  induction k with
  | zero => simp [p, pow_two, section_coeff, c]
  | succ k ih =>
    have eq := congrArg (fun Q : ℂ[X] ↦ Q.coeff k) de
    have zero : (P * E).coeff k = 0 := by
      rw [coeff_mul]; apply sum_eq_zero; intro ij hij
      rw [ez ij.2 (by have := mem_antidiagonal.mp hij; omega), mul_zero]
    rw [zero, coeff_sub, err_coeff, ih (by omega)] at eq
    change (P ^ 2).coeff (k + 1) = 1
    apply mul_left_cancel₀ (show (k : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
    linear_combination eq

private lemma prod_coeff (n : ℕ) : ((rev n) * (p n)).coeff n = (G n : ℂ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [rev, p, G, ofReal_sum, ofReal_pow]
  rw [← sum_range_reflect (fun k ↦ (c k : ℂ) ^ 2) (n + 1)]
  apply sum_congr rfl; intro k hk
  rw [section_coeff _ _ (by have := mem_range.mp hk; omega), section_coeff _ _ (Nat.sub_le ..)]
  simp [pow_two]

private lemma denom_ne (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : (p n).eval z ≠ 0 := by
  cases n with
  | zero => simp [p, section_eval, c]
  | succ n =>
    intro root
    let a : Fin (n + 1 + 1) → ℝ := fun k ↦ c k
    have hroot : (∑ k : Fin (n + 1 + 1), Polynomial.C (a k : ℂ) * X ^ (k : ℕ)).IsRoot z := by
      change (∑ k : Fin (n + 1 + 1), Polynomial.C (c k : ℂ) * X ^ (k : ℕ)).eval z = 0
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Polynomial.C (c k : ℂ) * X ^ k)]
      exact root
    have lo := (MathlibExt.Analysis.Complex.EnestromKakeya.enestrom_kakeya_zero_localization
      (Nat.succ_pos n) a (fun k ↦ c_pos k) z hroot).1
    let A := univ.image (fun k : Fin (n + 1) ↦ a k.castSucc / a k.succ)
    have nonemp : A.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin (n + 1)))⟩
    change A.min' nonemp ≤ ‖z‖ at lo
    obtain ⟨k, _, eq⟩ := mem_image.mp (Finset.min'_mem A nonemp)
    rw [← eq] at lo
    have gt : 1 < a k.castSucc / a k.succ := (one_lt_div (c_pos _)).mpr (c_lt k)
    linarith

private lemma rev_circle (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (rev n).eval z = z ^ n * conj ((p n).eval z) := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  simp only [p, rev, section_eval, map_sum, map_mul, map_pow, conj_ofReal, mul_sum]
  rw [← sum_range_reflect (fun k ↦ z ^ n * ((c k : ℂ) * conj z ^ k)) (n + 1)]
  apply sum_congr rfl; intro k hk
  have le : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  simp only [Nat.add_sub_cancel, ← inv_eq_conj hz, inv_pow]
  rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le le]]
  field_simp

private lemma poly_taylor (q : ℂ[X]) (n : ℕ) : taylor q.eval n = q.coeff n := by
  have der (j : ℕ) : iteratedDeriv j q.eval = (derivative^[j] q).eval := by
    induction j with
    | zero => simp
    | succ j ih =>
      ext z; rw [iteratedDeriv_succ, ih, Polynomial.deriv, Function.iterate_succ_apply']
  unfold taylor; rw [der]; change (derivative^[n] q).eval 0 / _ = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_ne_zero]

private lemma product_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (q : ℂ[X]) (n : ℕ) :
    taylor (fun z ↦ f z * q.eval z) n =
      ∑ k ∈ range (n + 1), taylor f k * q.coeff (n - k) := by
  have h := iteratedDeriv_fun_mul (n := n) (hf.contDiffAt) (q.differentiable.contDiff.contDiffAt)
  dsimp [taylor]; rw [h, sum_div]; apply sum_congr rfl; intro k hk
  have le : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  have fac : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have pc := poly_taylor q (n - k); unfold taylor at pc; rw [← pc]
  have nn (i : ℕ) : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp [nn]; linear_combination (iteratedDeriv k f 0 * iteratedDeriv (n - k) q.eval 0) * fac

private lemma taylor_dilate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) {u : ℂ} (hu : ‖u‖ < 1)
    (k : ℕ) : taylor (fun z ↦ f (u * z)) k = taylor f k * u ^ k := by
  have mp : Set.MapsTo (u * ·) D D := by
    intro z hz; simp only [mem_ball_iff_norm, sub_zero, norm_mul] at hz ⊢
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt (by simpa using hz)
  have h0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have h := iteratedDerivWithin_comp_const_smul (n := k) h0 isOpen_ball.uniqueDiffOn
    (hf.contDiffOn isOpen_ball) u mp
  rw [iteratedDerivWithin_of_isOpen isOpen_ball h0, mul_zero,
    iteratedDerivWithin_of_isOpen isOpen_ball h0, smul_eq_mul] at h
  simp only [taylor, h]; ring

private lemma coeff_circle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g B) (n : ℕ) :
    circleAverage (fun w ↦ w⁻¹ ^ n * g w) 0 1 = taylor g n := by
  have cint := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1) n Set.countable_empty hg.continuousOn
    (fun z hz ↦ (hg.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz.1))
  rw [circleAverage_eq_circleIntegral one_ne_zero]; simp only [sub_zero, smul_eq_mul] at cint ⊢
  have eq : (fun z : ℂ ↦ z⁻¹ * (z⁻¹ ^ n * g z)) = (fun z ↦ 1 / z ^ (n + 1) * g z) := by
    funext z; simp [pow_succ, mul_comm, mul_left_comm]
  rw [eq, cint]; unfold taylor; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma parseval (n : ℕ) : circleAverage (fun z ↦ ‖(p n).eval z‖ ^ 2) 0 1 = G n := by
  let q := rev n * p n
  have h := coeff_circle q.differentiableOn n
  rw [poly_taylor, prod_coeff] at h
  have integ : CircleIntegrable (fun z ↦ ‖(p n).eval z‖ ^ 2) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact ((p n).differentiable.continuous.norm.pow 2).continuousOn
  apply Complex.ofReal_injective; rw [← h, ← Complex.ofRealCLM_apply,
    ← ContinuousLinearMap.circleAverage_comp_comm _ integ]
  apply circleAverage_congr_sphere; intro z hz
  have norm : ‖z‖ = 1 := by simpa using hz
  have nz : z ≠ 0 := by intro e; simp [e] at norm
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_pow, q, eval_mul,
    rev_circle n norm, ← Complex.mul_conj', inv_pow]; field_simp [nz]

private lemma open_bound (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hb : ∀ w ∈ D, ‖f w‖ ≤ 1) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖∑ k ∈ range (n + 1), taylor f k * u ^ k‖ ≤ G n := by
  let P := p n
  let F (w : ℂ) := f (u * w)
  let g (w : ℂ) := F w * (P ^ 2).eval w
  have maps : Set.MapsTo (u * ·) B D := by
    intro w hw; rw [mem_ball_iff_norm, sub_zero, norm_mul]
    have bw : ‖w‖ ≤ 1 := by simpa [mem_closedBall_iff_norm] using hw
    exact (mul_le_of_le_one_right (norm_nonneg _) bw).trans_lt hu
  have ff : DifferentiableOn ℂ F B := hf.comp (by fun_prop) maps
  have gg : DifferentiableOn ℂ g B := ff.mul (P ^ 2).differentiableOn
  have zeroD : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have a0 := (ff.mono ball_subset_closedBall).analyticAt (isOpen_ball.mem_nhds zeroD)
  have ct := product_taylor a0 (P ^ 2) n
  have ts : taylor g n = ∑ k ∈ range (n + 1), taylor f k * u ^ k := by
    rw [show taylor g n = _ from ct]; apply sum_congr rfl; intro k hk
    rw [show (P ^ 2).coeff (n - k) = 1 from square_coeff n (Nat.sub_le ..), mul_one,
      show taylor F k = _ from taylor_dilate hf hu k]
  let K (w : ℂ) := w⁻¹ ^ n * g w
  have sph (z : ℂ) (hz : z ∈ sphere 0 (1 : ℝ)) : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have nz (z : ℂ) (hz : z ∈ sphere 0 (1 : ℝ)) : z ≠ 0 := by
    have ht := sph z hz; intro e; simp [e] at ht
  have ki : CircleIntegrable (fun z ↦ ‖K z‖) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact (((continuousOn_id.inv₀ nz).pow n).mul
      (gg.continuousOn.mono sphere_subset_closedBall)).norm
  have pi : CircleIntegrable (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact ((p n).differentiable.continuous.norm.pow 2).continuousOn
  rw [← ts, ← coeff_circle gg]
  apply (norm_circleAverage_le_circleAverage_norm (f := K)).trans
  rw [← parseval n]; apply circleAverage_mono ki pi
  intro z hz; rw [abs_one] at hz
  have bd := hb _ (maps (sphere_subset_closedBall hz))
  change ‖z⁻¹ ^ n * (f (u * z) * (P ^ 2).eval z)‖ ≤ _
  simp only [norm_mul, norm_pow, norm_inv, sph z hz, inv_one, one_pow, one_mul, eval_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) bd

private lemma sharp (n : ℕ) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧
    (∀ z ∈ D, ‖f z‖ ≤ 1) ∧ (∑ k ∈ range (n + 1), taylor f k) = (G n : ℂ) := by
  let P := p n; let R := rev n; let f (z : ℂ) := R.eval z / P.eval z
  have ne (z : ℂ) (hz : z ∈ B) : P.eval z ≠ 0 :=
    denom_ne n (by simpa [mem_closedBall_iff_norm] using hz)
  have df : DifferentiableOn ℂ f B := R.differentiableOn.div P.differentiableOn ne
  have cl : closure D = B := closure_ball (0 : ℂ) one_ne_zero
  have dc : DiffContOnCl ℂ f D := (show DifferentiableOn ℂ f (closure D) by rwa [cl]).diffContOnCl
  refine ⟨f, df.mono ball_subset_closedBall, fun z hz ↦ ?_, ?_⟩
  · apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball dc _ (subset_closure hz)
    intro w hw; rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw1 : ‖w‖ = 1 := by simpa [mem_sphere] using hw
    have nz := ne _ (sphere_subset_closedBall hw)
    change ‖(rev n).eval w / (p n).eval w‖ ≤ 1
    change (p n).eval w ≠ 0 at nz
    simp [rev_circle n hw1, hw1, div_self (norm_ne_zero_iff.mpr nz)]
  · have h0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
    have an := (df.mono ball_subset_closedBall).analyticAt (isOpen_ball.mem_nhds h0)
    have eq : (fun w ↦ f w * (P ^ 2).eval w) =ᶠ[𝓝 (0 : ℂ)] (R * P).eval := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      dsimp [f]; rw [eval_pow, eval_mul]; field_simp [ne _ (ball_subset_closedBall hz)]
    have coeff := product_taylor an (P ^ 2) n
    have eq' : taylor (fun w ↦ f w * (P ^ 2).eval w) n = taylor (R * P).eval n := by
      unfold taylor; rw [eq.iteratedDeriv_eq n]
    rw [eq', poly_taylor, prod_coeff] at coeff
    simpa only [show ∀ k, (P ^ 2).coeff (n - k) = 1 from fun k ↦ square_coeff n (Nat.sub_le ..),
      mul_one] using coeff.symm

/-- **Landau's sharp bound for Taylor sections.** If $f$ is holomorphic on the open unit disk
and $|f|\le1$ there, then every Taylor section $S_n(z)=\sum_{k=0}^n f^{(k)}(0)z^k/k!$ satisfies
$|S_n(z)|\le G_n=\sum_{k=0}^n[\binom{2k}{k}/4^k]^2$ for all $|z|\le1$.
For each $n$ some such $f$ attains $S_n(1)=G_n$. No boundary values of $f$ are required.

Source: L. V. Kovalev, *Sharp bounds for some segments of bounded power series*, Arkiv för
Matematik 64 (2026), no. 2, 273–282, [DOI](https://doi.org/10.4310/ARKIV.2026.v64.n2.a4),
read in [arXiv:2507.04544v1](https://arxiv.org/pdf/2507.04544v1), §1, (1.2), p. 2, attributed
to Landau [8]; Theorem 1.4 and the following discussion, p. 3, give the coefficient pairing and
reciprocal-polynomial extremizer, with the general theorem attributed to Szász [10]. -/
theorem sharp_taylor_section (n : ℕ) :
    let G := ∑ k ∈ range (n + 1), ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2
    let S := fun (f : ℂ → ℂ) (z : ℂ) ↦ ∑ k ∈ range (n + 1),
      (iteratedDeriv k f 0 / (k.factorial : ℂ)) * z ^ k
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → (∀ w ∈ ball 0 1, ‖f w‖ ≤ 1) →
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖S f z‖ ≤ G) ∧
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ w ∈ ball 0 1, ‖f w‖ ≤ 1) ∧
      S f 1 = (G : ℂ) := by
  constructor
  · intro f hf hb z hz
    let s := sectionPoly n (taylor f)
    have e : D ⊆ {u : ℂ | ‖s.eval u‖ ≤ G n} := by
      intro u hu; change ‖s.eval u‖ ≤ _; rw [section_eval]; exact open_bound n hf hb
        (by simpa [mem_ball_iff_norm] using hu)
    have hc : IsClosed {u : ℂ | ‖s.eval u‖ ≤ G n} :=
      isClosed_le s.differentiable.continuous.norm continuous_const
    have inside : z ∈ closure D := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; simpa [mem_closedBall_iff_norm]
    have out := closure_minimal e hc inside
    change ‖s.eval z‖ ≤ G n at out; rw [section_eval] at out; exact out
  · obtain ⟨f, hf, hb, eq⟩ := sharp n; exact ⟨f, hf, hb, by simpa [taylor, G, c] using eq⟩

end Complex.Landau
