/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.SplittingIteration
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Ostrowski–Reich theorem for successive overrelaxation -/

public section
namespace Matrix
namespace OstrowskiReich
open Filter Function Finset Metric
open scoped Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
private abbrev V (ι : Type*) := ι → ℝ
private abbrev energy (A : Matrix ι ι ℝ) (x : V ι) := x ⬝ᵥ (A *ᵥ x)
private noncomputable abbrev sweep (A : Matrix ι ι ℝ) (w : ℝ) (b : V ι) :=
  if w = 0 then id else A.sorStep w b
private abbrev solves (A : Matrix ι ι ℝ) (f : V ι → V ι → V ι) :=
  ∀ b x₀, ∃ x, A *ᵥ x = b ∧ Tendsto (fun k : ℕ ↦ (f b)^[k] x₀) atTop (𝓝 x)
private noncomputable abbrev G (A : Matrix ι ι ℝ) (w : ℝ) :=
  (A.sorPreconditioner w)⁻¹ * (A.sorPreconditioner w - A)

omit [LinearOrder ι] [Nonempty ι] in
private lemma continuous_energy (A : Matrix ι ι ℝ) : Continuous (energy A) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

omit [LinearOrder ι] [Nonempty ι] in
private lemma energy_smul (A : Matrix ι ι ℝ) (r : ℝ) (x : V ι) :
    energy A (r • x) = r ^ 2 * energy A x := by
  simp only [energy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

omit [LinearOrder ι] [Nonempty ι] in
private lemma energy_pos {A : Matrix ι ι ℝ} (pd : A.PosDef) {x : V ι} (hx : x ≠ 0) :
    0 < energy A x := by simpa using pd.dotProduct_mulVec_pos hx

omit [LinearOrder ι] [Nonempty ι] in
private lemma energy_nonneg {A : Matrix ι ι ℝ} (pd : A.PosDef) (x : V ι) : 0 ≤ energy A x := by
  by_cases z : x = 0
  · simp [z, energy]
  · exact (energy_pos pd z).le

omit [Nonempty ι] in
private lemma identity {A : Matrix ι ι ℝ} (sy : A.IsSymm) (hd : ∀ i, 0 < A i i)
    {w : ℝ} (hw : w ≠ 0) (x : V ι) :
    let y := G A w *ᵥ x
    energy A x - energy A y = (2 / w - 1) * ∑ i, A i i * (x i - y i) ^ 2 := by
  intro y
  let M := A.sorPreconditioner w
  let d := x - y
  have mi := A.isUnit_det_sorPreconditioner (fun i ↦ (hd i).ne') hw
  have up : M *ᵥ d = A *ᵥ x := by
    dsimp only [d, y]; rw [mulVec_sub, mulVec_mulVec]; change _ - (M * (M⁻¹ * (M - A))) *ᵥ x = _
    rw [← Matrix.mul_assoc, mul_nonsing_inv M mi, Matrix.one_mul, sub_mulVec]; abel
  have sym (u v : V ι) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    simpa [sy.eq] using A.dotProduct_transpose_mulVec u v
  have key : M + Mᵀ - A = diagonal fun i ↦ (2 / w - 1) * A i i := by
    ext i j; rcases lt_trichotomy i j with h | rfl | h
    · have s := sy.apply i j
      simp [M, sorPreconditioner, strictLowerPart, Function.swap, h, h.ne, h.not_gt, s]
    · simp [M, sorPreconditioner, strictLowerPart, Function.swap, diag]; ring
    · simp [M, sorPreconditioner, strictLowerPart, Function.swap, h, h.not_gt, h.ne']
  calc energy A x - energy A y = 2 * (d ⬝ᵥ (A *ᵥ x)) - energy A d := by
         have yd : y = x - d := by dsimp [d]; abel
         conv_lhs => rw [yd]
         simp only [energy, mulVec_sub, sub_dotProduct, dotProduct_sub, sym x d]; ring
       _ = d ⬝ᵥ ((M + Mᵀ - A) *ᵥ d) := by
         rw [← up, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
           dotProduct_transpose_mulVec]; dsimp only [energy]; ring
       _ = _ := by
         rw [key]; simp only [dotProduct, mulVec_diagonal, mul_sum]
         apply sum_congr rfl; intro i _; change _ = _ * (A i i * (d i) ^ 2); ring

omit [Nonempty ι] in
private lemma drop_pos {A : Matrix ι ι ℝ} (hd : ∀ i, 0 < A i i) {w : ℝ} (hw : w ≠ 0)
    (inj : Injective A.mulVec) {x : V ι} (nx : x ≠ 0) :
    0 < ∑ i, A i i * (x i - (G A w *ᵥ x) i) ^ 2 := by
  have distinct : x ≠ G A w *ᵥ x := by
    intro eq
    have fixed : A.sorStep w 0 x = x := by simpa [sorStep, splittingStep, G] using eq.symm
    have ker := (splittingStep_eq_self_iff (A := A) (M := A.sorPreconditioner w)
      (N := A.sorPreconditioner w - A) (by abel)
      (A.isUnit_det_sorPreconditioner (fun i ↦ (hd i).ne') hw)).mp fixed
    exact nx (inj (by simpa using ker))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ (G A w *ᵥ x) i := by by_contra! h; exact distinct (funext h)
  exact sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i, mem_univ i, mul_pos (hd i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

-- Strict descent of a positive quadratic energy is uniform on the unit sphere.
omit [LinearOrder ι] in
private lemma powers_decay {A B : Matrix ι ι ℝ} (pd : A.PosDef)
    (drop : ∀ x ≠ 0, energy A (B *ᵥ x) < energy A x) (x : V ι) :
    Tendsto (fun k : ℕ ↦ B.mulVec^[k] x) atTop (𝓝 0) := by
  let K := sphere (0 : V ι) 1
  have nonempty : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have nz {v : V ι} (hv : v ∈ K) : v ≠ 0 := by intro e; simp [K, e] at hv
  let f (v : V ι) := energy A (B *ᵥ v) / energy A v
  have cont : ContinuousOn f K :=
    ((continuous_energy A).comp (continuous_const.matrix_mulVec continuous_id)).continuousOn.div
      (continuous_energy A).continuousOn (fun v hv ↦ (energy_pos pd (nz hv)).ne')
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V ι) 1).exists_isMinOn nonempty
    (continuous_energy A).continuousOn
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : V ι) 1).exists_isMaxOn nonempty cont
  let c := energy A u
  let r := f v
  have cp : 0 < c := energy_pos pd (nz hu)
  have rp : 0 ≤ r := div_nonneg (energy_nonneg pd _) (energy_pos pd (nz hv)).le
  have rt : r < 1 := (div_lt_one (energy_pos pd (nz hv))).mpr (drop v (nz hv))
  have bounds (z : V ι) : c * ‖z‖^2 ≤ energy A z ∧ energy A (B *ᵥ z) ≤ r * energy A z := by
    by_cases ez : z = 0
    · simp [ez, energy]
    have npos := norm_pos_iff.mpr ez
    let y := ‖z‖⁻¹ • z
    have unit : y ∈ K := mem_sphere_zero_iff_norm.mpr (by simp [y, norm_smul, npos.ne'])
    have e : ‖z‖ • y = z := by simp [y, smul_smul, npos.ne']
    have lo : c ≤ energy A y := hmin unit
    have hi : energy A (B *ᵥ y) ≤ r * energy A y :=
      (div_le_iff₀ (energy_pos pd (nz unit))).mp (hmax unit)
    have a : energy A z = ‖z‖^2 * energy A y := by conv_lhs => rw [← e]; rw [energy_smul]
    have b : energy A (B *ᵥ z) = ‖z‖^2 * energy A (B *ᵥ y) := by
      conv_lhs => rw [← e, mulVec_smul, energy_smul]
    rw [a, b]; constructor <;> nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr lo),
      mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hi)]
  let z (k : ℕ) := B.mulVec^[k] x
  have geom (k : ℕ) : energy A (z k) ≤ r ^ k * energy A x := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      change energy A (B.mulVec^[k + 1] x) ≤ _; rw [iterate_succ_apply', pow_succ']
      exact (bounds (z k)).2.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih rp)
  have sq (k : ℕ) : ‖z k‖^2 ≤ r ^ k * energy A x / c := by
    apply (le_div_iff₀ cp).mpr; linarith [(bounds (z k)).1, geom k]
  have lim : Tendsto (fun k : ℕ ↦ r ^ k * energy A x / c) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one rp rt).mul_const (energy A x)).div_const c
  apply squeeze_zero_norm (fun k ↦ Real.le_sqrt_of_sq_le (sq k))
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp lim

omit [Nonempty ι] in
private lemma iter_zero {A : Matrix ι ι ℝ} {w : ℝ} (nw : w ≠ 0) (x : V ι) (k : ℕ) :
    (sweep A w 0)^[k] x = (G A w).mulVec^[k] x := by
  have e : sweep A w 0 = (G A w).mulVec := by ext v i; simp [sweep, nw, sorStep, splittingStep, G]
  rw [e]

omit [Nonempty ι] in
private lemma homogeneous {A : Matrix ι ι ℝ} {w : ℝ} (nw : w ≠ 0) (cv : solves A (sweep A w)) :
    Injective A.mulVec ∧ ∀ x, Tendsto (fun k : ℕ ↦ (G A w).mulVec^[k] x) atTop (𝓝 0) := by
  have onto : Surjective A.mulVec := fun b ↦ by obtain ⟨x, hx, _⟩ := cv b 0; exact ⟨x, hx⟩
  have inj := mulVec_injective_iff_isUnit.mpr (mulVec_surjective_iff_isUnit.mp onto)
  refine ⟨inj, fun x ↦ ?_⟩
  obtain ⟨u, eq, h⟩ := cv 0 x
  obtain rfl : u = 0 := inj (by simpa using eq)
  simpa only [iter_zero nw] using h

private lemma forward {A : Matrix ι ι ℝ} (sy : A.IsSymm) (hd : ∀ i, 0 < A i i)
    (pd : A.PosDef) {w : ℝ} (lo : 0 < w) (hi : w < 2) : solves A (sweep A w) := by
  have p : 0 < 2 / w - 1 := sub_pos.mpr ((one_lt_div lo).mpr hi)
  have fall (x : V ι) (hx : x ≠ 0) : energy A (G A w *ᵥ x) < energy A x := by
    have t := identity sy hd lo.ne' x; dsimp only at t
    linarith [mul_pos p (drop_pos hd lo.ne' pd.mulVec_injective hx)]
  intro b x₀
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.mpr pd.isUnit) b
  refine ⟨u, hu, ?_⟩
  have fixed : A.sorStep w b u = u := (splittingStep_eq_self_iff (by abel)
    (A.isUnit_det_sorPreconditioner (fun i ↦ (hd i).ne') lo.ne')).mpr hu
  have update (v : V ι) : sweep A w b (u + v) = u + G A w *ᵥ v := by
    rw [sweep, ite_eq_right lo.ne']; change G A w *ᵥ (u + v) + _ = _; rw [mulVec_add]
    change G A w *ᵥ u + (A.sorPreconditioner w)⁻¹ *ᵥ b = u at fixed
    calc _ = (G A w *ᵥ u + (A.sorPreconditioner w)⁻¹ *ᵥ b) + G A w *ᵥ v := by abel
         _ = _ := by rw [fixed]
  have orbit (k : ℕ) : (sweep A w b)^[k] x₀ = u + (G A w).mulVec^[k] (x₀ - u) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, update, iterate_succ_apply']
  simp_rw [orbit]; simpa only [add_zero] using (powers_decay pd fall (x₀ - u)).const_add u

omit [Nonempty ι] in
private lemma reverse {A : Matrix ι ι ℝ} (sy : A.IsSymm) (hd : ∀ i, 0 < A i i)
    {w : ℝ} (lo : 0 < w) (hi : w < 2) (cv : solves A (sweep A w)) : A.PosDef := by
  obtain ⟨inj, decay⟩ := homogeneous lo.ne' cv
  have p : 0 < 2 / w - 1 := sub_pos.mpr ((one_lt_div lo).mpr hi)
  have fall (x : V ι) (hx : x ≠ 0) : energy A (G A w *ᵥ x) < energy A x := by
    have t := identity sy hd lo.ne' x; dsimp only at t
    linarith [mul_pos p (drop_pos hd lo.ne' inj hx)]
  have nonneg (x : V ι) : 0 ≤ energy A x := by
    have bound (k : ℕ) : energy A ((G A w).mulVec^[k] x) ≤ energy A x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply']; by_cases e : (G A w).mulVec^[k] x = 0
        · simpa [e, energy] using ih
        · exact (fall _ e).le.trans ih
    have lim := ((continuous_energy A).tendsto 0).comp (decay x)
    simpa [energy] using le_of_tendsto' lim bound
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr sy)
  intro x hx; simpa using lt_of_le_of_lt (nonneg (G A w *ᵥ x)) (fall x hx)

private lemma range_of_convergence {A : Matrix ι ι ℝ} (sy : A.IsSymm) (hd : ∀ i, 0 < A i i)
    (pd : A.PosDef) {w : ℝ} (cv : solves A (sweep A w)) : 0 < w ∧ w < 2 := by
  by_cases nw : w = 0
  · subst w; obtain ⟨x, hx, lim⟩ := cv (1 : V ι) 0
    have z : x = 0 := (show (0 : V ι) = x by simpa [sweep] using lim).symm
    exact False.elim (one_ne_zero (by simpa [z] using hx.symm : (1 : V ι) = 0))
  obtain ⟨_, decay⟩ := homogeneous nw cv
  by_contra! bad
  have coeff : 2 / w - 1 ≤ 0 := by
    rcases lt_or_gt_of_ne nw with neg | pos
    · linarith [div_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 by norm_num) neg.le]
    · have ge := bad pos; exact sub_nonpos.mpr ((div_le_one pos).mpr ge)
  have rise (x : V ι) : energy A x ≤ energy A (G A w *ᵥ x) := by
    have t := identity sy hd nw x; dsimp only at t
    have nn := sum_nonneg (s := univ) fun i _ ↦
      mul_nonneg (hd i).le (sq_nonneg (x i - (G A w *ᵥ x) i))
    linarith [mul_nonpos_of_nonpos_of_nonneg coeff nn]
  let x := (1 : V ι)
  have lower (k : ℕ) : energy A x ≤ energy A ((G A w).mulVec^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (rise _)
  have lim := ((continuous_energy A).tendsto 0).comp (decay x)
  have nm : energy A x ≤ 0 := by simpa [energy] using ge_of_tendsto' lim lower
  exact (energy_pos pd (one_ne_zero : x ≠ 0)).not_ge nm

end OstrowskiReich

open Filter Function OstrowskiReich in
open scoped Topology in
/-- **Ostrowski–Reich convergence theorem for successive overrelaxation.** Let $A$ be a
nonempty real symmetric square matrix with positive diagonal. Convergence means that for
every right-hand side $b$ and starting vector $x_0$, the iterates tend to a solution of
$Ax=b$. For $0<\omega<2$, SOR converges in this sense if and only if $A$ is positive
definite. If $A$ is positive definite, Gauss–Seidel converges, and the real SOR parameters
for which convergence holds are exactly $0<\omega<2$. At zero weight each update keeps the
old vector.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*,
[2nd ed.](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), SIAM (2003), §4.2.4,
Theorem 4.10 and the preceding paragraph, p. 122, for the fixed-weight equivalence. The
zero-weight convention is the specialization of §4.1 (4.12), p. 107.

Source: J. W. Demmel, Math 221, Fall 2024, Lecture 12,
[Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt),
Theorem 3, for the exact parameter interval in the positive definite case. The notes refer
to Theorem 6.5 of Demmel's textbook (not read). -/
theorem ostrowski_reich {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (sy : A.IsSymm) (hd : ∀ i, 0 < A i i) :
    let converges := fun f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) ↦
      ∀ b x₀, ∃ x, A *ᵥ x = b ∧ Tendsto (fun k : ℕ ↦ (f b)^[k] x₀) atTop (𝓝 x)
    let sor := fun (ω : ℝ) (b : ι → ℝ) ↦ if ω = 0 then id else A.sorStep ω b
    (∀ ω : ℝ, 0 < ω → ω < 2 → (converges (sor ω) ↔ A.PosDef)) ∧
    (A.PosDef → converges A.gaussSeidelStep ∧ (∀ ω : ℝ, converges (sor ω) ↔ 0 < ω ∧ ω < 2)) := by
  refine ⟨fun w lo hi ↦ ⟨reverse sy hd lo hi, fun pd ↦ forward sy hd pd lo hi⟩, ?_⟩
  intro pd; constructor
  · have eq : sweep A 1 = A.gaussSeidelStep := by
      funext b x; simp [sweep, sorStep_one]
    rw [← eq]; exact forward sy hd pd zero_lt_one one_lt_two
  · exact fun _ ↦ ⟨range_of_convergence sy hd pd, fun ⟨lo, hi⟩ ↦ forward sy hd pd lo hi⟩

end Matrix
