/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.AgeStructuredPatchThreshold
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.CooperativeComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stationarity from logistic age characteristics

The stationary return integrates over `(0,B)`. Here `B` is an integration cutoff, not necessarily
an individual's maximal lifespan or the last fertile age. Interpreting this return as lifetime
reproduction requires a terminal age at the cutoff or vanishing fertility beyond it.
Write `G = D - diag μ` for linear motion and `q = μ/L` for the
quadratic mortality coefficient. The response to a constant newborn vector `x` solves the age ODE
`u′ = G u - q u²`, with componentwise multiplication. We compare solutions of this ODE rather
than postulating monotonicity or homogeneity of the fertility integral.

Sources: Kozlov, Radosavljevic, Tkachev and Wennergren, arXiv:1608.04492v1, §§2–3;
doi:10.1007/s00285-021-01701-3, §§2.1–2.2 and 5.2–5.3 (logistic case of equation (8)).
-/

@[expose] public section

noncomputable section

namespace AgeStructuredPatch

open MeasureTheory Set Filter Matrix Real
open scoped Matrix Topology BigOperators

/-- A finite-patch logistic model on the closed interval from birth to an integration cutoff `B`.
`G = D - diag μ` is the linear generator, `q = μ/L` the quadratic mortality, `m` fertility,
`Y` the linear age flow, and `Φ` the nonnegative logistic characteristic started at a newborn
vector. The flow fields specify just their initial conditions and ordinary differential equations.
Hypotheses: the patch set is finite and `0 < α < B`. The lower bound `α` need not be the first
 age of positive fertility, and the model does not constrain fertility beyond `B`.
Hypotheses: `C ≥ 0` bounds row sums of `G` from above and diagonal entries from below by `-C`.
Hypotheses: off-diagonal entries of `G` are nonnegative and `0 < δ ≤ qᵢ ≤ Q` on `[0,B]`.
Hypotheses: fertility is nonnegative and continuous on `[0,B]` and zero on `[0,α)`.
Hypotheses: `Y(a)x` is continuous on `[0,B]`, starts at `x` and has derivative `G(a)Y(a)x`
 on `(0,B]`. `Φ(a,x)` for `x ≥ 0` is nonnegative and continuous there, starts at `x`, and its
 derivative on `(0,B]` is `G(a)Φ(a,x) - q(a)Φ(a,x)²`.
Sources: doi:10.1007/s00285-021-01701-3, §§2.1–2.2, (8), (10)–(11);
 arXiv:1608.04492v1, §§2–3. Here the bounds apply only on the compact integration window. -/
structure LogisticWindow (ι : Type*) [Fintype ι] where
  B : ℝ
  α : ℝ
  C : ℝ
  δ : ℝ
  Q : ℝ
  G : ℝ → Matrix ι ι ℝ
  q : ℝ → ι → ℝ
  m : ℝ → ι → ℝ
  Y : ℝ → Matrix ι ι ℝ
  Φ : ℝ → (ι → ℝ) → ι → ℝ
  alpha_pos : 0 < α
  alpha_lt : α < B
  rate_nonneg : 0 ≤ C
  crowd_pos : 0 < δ
  crowd_bounds : ∀ a ∈ Icc 0 B, ∀ i, δ ≤ q a i ∧ q a i ≤ Q
  metzler : ∀ a ∈ Icc 0 B, ∀ i j, i ≠ j → 0 ≤ G a i j
  row_le : ∀ a ∈ Icc 0 B, ∀ i, ∑ j, G a i j ≤ C
  diag_le : ∀ a ∈ Icc 0 B, ∀ i, -C ≤ G a i i
  fertility_nonneg : ∀ a ∈ Icc 0 B, 0 ≤ m a
  fertility_cont : ∀ i, ContinuousOn (fun a => m a i) (Icc 0 B)
  fertility_early : ∀ a ∈ Ico 0 α, m a = 0
  linear_zero : ∀ x, (Y 0).mulVec x = x
  linear_cont : ∀ x i, ContinuousOn (fun a => (Y a).mulVec x i) (Icc 0 B)
  linear_deriv : ∀ x a, a ∈ Ioc 0 B → ∀ i, HasDerivAt (fun s => (Y s).mulVec x i)
    ((G a).mulVec ((Y a).mulVec x) i) a
  flow_zero : ∀ x, 0 ≤ x → Φ 0 x = x
  flow_nonneg : ∀ x, 0 ≤ x → ∀ a ∈ Icc 0 B, 0 ≤ Φ a x
  flow_cont : ∀ x, 0 ≤ x → ∀ i, ContinuousOn (fun a => Φ a x i) (Icc 0 B)
  flow_deriv : ∀ x, 0 ≤ x → ∀ a ∈ Ioc 0 B, ∀ i, HasDerivAt (fun s => Φ s x i)
    ((G a).mulVec (Φ a x) i - q a i * (Φ a x i) ^ 2) a

namespace LogisticWindow

variable {ι : Type*} [Fintype ι] (P : LogisticWindow ι)

private lemma q_nonneg {a : ℝ} (ha : a ∈ Icc 0 P.B) (i : ι) : 0 ≤ P.q a i :=
  P.crowd_pos.le.trans (P.crowd_bounds a ha i).1

private lemma linear_compare (u v du dv : ℝ → ι → ℝ)
    (hu : ∀ i, ContinuousOn (fun a => u a i) (Icc 0 P.B))
    (hv : ∀ i, ContinuousOn (fun a => v a i) (Icc 0 P.B))
    (hdu : ∀ a ∈ Ioc 0 P.B, ∀ i, HasDerivAt (fun s => u s i) (du a i) a)
    (hdv : ∀ a ∈ Ioc 0 P.B, ∀ i, HasDerivAt (fun s => v s i) (dv a i) a)
    (h0 : u 0 ≤ v 0) (hd : ∀ a ∈ Ioc 0 P.B, (P.G a).mulVec (v a - u a) ≤ dv a - du a) :
    ∀ a ∈ Icc 0 P.B, u a ≤ v a := by
  have H := CooperativeComparison.nonneg_of_mulVec_le_deriv (C := P.C) P.G
    (fun a => v a - u a) (fun a => dv a - du a) (fun i => (hv i).sub (hu i))
    (fun a ha i => (hdv a ha i).sub (hdu a ha i)) (sub_nonneg.mpr h0) hd
    (fun a h => P.metzler a ⟨h.1.le, h.2⟩) (fun a h => P.row_le a ⟨h.1.le, h.2⟩)
  exact fun a ha => sub_nonneg.mp (H a ha)

private lemma nonlinear_compare (u v du dv : ℝ → ι → ℝ)
    (hu : ∀ i, ContinuousOn (fun a => u a i) (Icc 0 P.B))
    (hv : ∀ i, ContinuousOn (fun a => v a i) (Icc 0 P.B))
    (hdu : ∀ a ∈ Ioc 0 P.B, ∀ i, HasDerivAt (fun s => u s i) (du a i) a)
    (hdv : ∀ a ∈ Ioc 0 P.B, ∀ i, HasDerivAt (fun s => v s i) (dv a i) a)
    (hun : ∀ a ∈ Icc 0 P.B, 0 ≤ u a) (hvn : ∀ a ∈ Icc 0 P.B, 0 ≤ v a)
    (h0 : u 0 ≤ v 0)
    (hlo : ∀ a ∈ Ioc 0 P.B, ∀ i, du a i ≤ (P.G a).mulVec (u a) i - P.q a i * (u a i) ^ 2)
    (hhi : ∀ a ∈ Ioc 0 P.B, ∀ i, (P.G a).mulVec (v a) i - P.q a i * (v a i) ^ 2 ≤ dv a i) :
    ∀ a ∈ Icc 0 P.B, u a ≤ v a := by
  classical
  let d (a : ℝ) (i : ι) := P.q a i * (u a i + v a i)
  let A (a : ℝ) := P.G a - Matrix.diagonal (d a)
  have hd (a : ℝ) (ha : a ∈ Icc 0 P.B) (i : ι) : 0 ≤ d a i :=
    mul_nonneg (P.q_nonneg ha i) (add_nonneg (hun a ha i) (hvn a ha i))
  have H := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := P.B) (C := P.C) A
    (fun a => v a - u a) (fun a => dv a - du a) (fun i => (hv i).sub (hu i))
    (fun a ha i => (hdv a ha i).sub (hdu a ha i)) (sub_nonneg.mpr h0) (by
      intro a ha i
      have heq : (A a).mulVec (v a - u a) i = (P.G a).mulVec (v a) i -
          (P.G a).mulVec (u a) i - d a i * (v a i - u a i) := by
        simp [A, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, sub_mul, mul_sub,
          Finset.sum_sub_distrib]
        ring
      rw [heq]; change _ ≤ dv a i - du a i
      dsimp [d]; nlinarith [hlo a ha i, hhi a ha i]) (by
      intro a ha i j hij
      simpa [A, Matrix.diagonal_apply_ne _ hij] using P.metzler a ⟨ha.1.le, ha.2⟩ i j hij) (by
      intro a ha i
      calc ∑ j, A a i j ≤ ∑ j, P.G a i j := Finset.sum_le_sum fun j _ => by
             change P.G a i j - Matrix.diagonal (d a) i j ≤ _
             simp only [Matrix.diagonal_apply]; split <;> simp [hd a ⟨ha.1.le, ha.2⟩ i]
           _ ≤ _ := P.row_le a ⟨ha.1.le, ha.2⟩ i)
  exact fun a ha => sub_nonneg.mp (H a ha)

private def vel (a : ℝ) (v : ι → ℝ) (i : ι) := (P.G a).mulVec v i - P.q a i * (v i) ^ 2

private lemma flow_le_linear (x : ι → ℝ) (hx : 0 ≤ x) :
    ∀ a ∈ Icc 0 P.B, P.Φ a x ≤ (P.Y a).mulVec x := by
  apply P.linear_compare (fun a => P.Φ a x) (fun a => (P.Y a).mulVec x)
    (fun a => P.vel a (P.Φ a x)) (fun a => (P.G a).mulVec ((P.Y a).mulVec x))
    (P.flow_cont x hx) (P.linear_cont x) (P.flow_deriv x hx) (P.linear_deriv x)
    (by rw [P.flow_zero x hx, P.linear_zero])
  intro a ha i; rw [Matrix.mulVec_sub]
  change _ - _ ≤ _ - (_ - P.q a i * (P.Φ a x i) ^ 2)
  linarith [mul_nonneg (P.q_nonneg ⟨ha.1.le, ha.2⟩ i) (sq_nonneg (P.Φ a x i))]

private lemma flow_mono {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    ∀ a ∈ Icc 0 P.B, P.Φ a x ≤ P.Φ a y := by
  apply P.nonlinear_compare (fun a => P.Φ a x) (fun a => P.Φ a y)
    (fun a => P.vel a (P.Φ a x)) (fun a => P.vel a (P.Φ a y))
    (P.flow_cont x hx) (P.flow_cont y hy) (P.flow_deriv x hx) (P.flow_deriv y hy)
    (P.flow_nonneg x hx) (P.flow_nonneg y hy) (by simpa [P.flow_zero _ hx, P.flow_zero _ hy])
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

private lemma flow_cap (x : ι → ℝ) (hx : 0 ≤ x) {a : ℝ} (ha : a ∈ Icc P.α P.B) (i : ι) :
    P.Φ a x i ≤ exp (P.C * P.B) / (P.δ * P.α) := by
  classical
  let R := ∑ j, x j
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hx j
  let E (s : ℝ) := exp (P.C * s)
  let D (s : ℝ) := 1 + P.δ * R * s
  let b (s : ℝ) := R * E s / D s
  let db (s : ℝ) := P.C * b s - (P.δ * R / D s) * b s
  have hD {s : ℝ} (hs : 0 ≤ s) : 0 < D s := by dsimp [D]; positivity [P.crowd_pos]
  have hb {s : ℝ} (hs : 0 ≤ s) : 0 ≤ b s := div_nonneg (mul_nonneg hR (exp_pos _).le) (hD hs).le
  have he (s : ℝ) : HasDerivAt E (P.C * E s) s := by
    convert (((hasDerivAt_id s).const_mul P.C).exp) using 1 <;> dsimp [E]; ring
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt b (db s) s := by
    have hh : HasDerivAt D (P.δ * R) s := by
      simpa [D] using (((hasDerivAt_id s).const_mul (P.δ * R)).const_add 1)
    convert ((he s).const_mul R).div hh (hD hs).ne' using 1
    dsimp [db, b]; field_simp [(hD hs).ne']
  have H := P.nonlinear_compare (fun s => P.Φ s x) (fun s _ => b s)
    (fun s => P.vel s (P.Φ s x)) (fun s _ => db s) (P.flow_cont x hx)
    (fun _ s hs => (hd s hs.1).continuousAt.continuousWithinAt) (P.flow_deriv x hx)
    (fun s hs _ => hd s hs.1.le) (P.flow_nonneg x hx) (fun _ hs _ => hb hs.1) (by
      rw [P.flow_zero x hx]; intro j; simpa [b, E, D, R] using
        (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hx k) (Finset.mem_univ j)))
    (fun _ _ _ => le_rfl) (by
      intro s hs j
      have hs' : s ∈ Icc 0 P.B := ⟨hs.1.le, hs.2⟩
      have h1 : 1 ≤ E s := one_le_exp_iff.mpr (mul_nonneg P.rate_nonneg hs'.1)
      have h2 : R / D s ≤ b s := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hR h1) (hD hs'.1).le
      have h3 : (P.δ * R / D s) ≤ P.q s j * b s := by
        rw [mul_div_assoc]; exact mul_le_mul (P.crowd_bounds s hs' j).1 h2
          (div_nonneg hR (hD hs'.1).le) (P.q_nonneg hs' j)
      have h4 := mul_le_mul_of_nonneg_right h3 (hb hs'.1)
      have h5 := mul_le_mul_of_nonneg_right (P.row_le s hs' j) (hb hs'.1)
      change (P.G s).mulVec (fun _ => b s) j - P.q s j * b s ^ 2 ≤ db s
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, db]; nlinarith)
  apply (H a ⟨P.alpha_pos.le.trans ha.1, ha.2⟩ i).trans
  apply (div_le_div_iff₀ (hD (P.alpha_pos.le.trans ha.1)) (mul_pos P.crowd_pos P.alpha_pos)).mpr
  have hE : E a ≤ exp (P.C * P.B) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha.2 P.rate_nonneg)
  have hδ : P.δ * R * P.α ≤ D a := by
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_left ha.1 (mul_nonneg P.crowd_pos.le hR)]
  calc R * E a * (P.δ * P.α) = E a * (P.δ * R * P.α) := by ring
       _ ≤ _ := mul_le_mul hE hδ (by positivity [P.crowd_pos, P.alpha_pos]) (exp_pos _).le

private lemma flow_sandwich (x : ι → ℝ) (hx : 0 ≤ x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, 0 < z → ∀ a ∈ Icc 0 P.B, ∀ i,
      exp (-(z * M) * a) * (z * (P.Y a).mulVec x i) ≤ P.Φ a (z • x) i ∧
      P.Φ a (z • x) i ≤ z * (P.Y a).mulVec x i := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : ι → ℝ, ∀ i, ∀ a ∈ Icc 0 P.B, (P.Y a).mulVec x i ≤ U i := by
    choose U hU using fun i => isCompact_Icc.bddAbove_image (P.linear_cont x i)
    exact ⟨U, fun i a ha => hU i ⟨a, ha, rfl⟩⟩
  let H := ∑ i, |U i|
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := max P.Q 0 * H
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) hH
  refine ⟨M, hM, fun z hz => ?_⟩
  have hzx : 0 ≤ z • x := fun i => mul_nonneg hz.le (hx i)
  let y (a : ℝ) := (P.Y a).mulVec (z • x)
  have hy (a : ℝ) (ha : a ∈ Icc 0 P.B) : 0 ≤ y a :=
    (P.flow_nonneg _ hzx a ha).trans (P.flow_le_linear _ hzx a ha)
  have hyH (a : ℝ) (ha : a ∈ Icc 0 P.B) (i : ι) : y a i ≤ z * H := by
    change ((P.Y a).mulVec (z • x)) i ≤ _
    rw [Matrix.mulVec_smul]; apply mul_le_mul_of_nonneg_left _ hz.le
    exact (hU i a ha).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => abs_nonneg (U k)) (Finset.mem_univ i)))
  let E (s : ℝ) := exp (-(z * M) * s)
  have he (s : ℝ) : HasDerivAt E (-(z * M) * E s) s := by
    convert (((hasDerivAt_id s).const_mul (-(z * M))).exp) using 1 <;> dsimp [E]; ring
  let l (s : ℝ) := E s • y s
  let dl (s : ℝ) (i : ι) := (-(z * M) * E s) * y s i + E s * (P.G s).mulVec (y s) i
  have h := P.nonlinear_compare l (fun s => P.Φ s (z • x)) dl
    (fun s => P.vel s (P.Φ s (z • x)))
    (fun i => (continuous_iff_continuousAt.mpr (fun s => (he s).continuousAt)).continuousOn.mul
      (P.linear_cont _ i)) (P.flow_cont _ hzx)
    (fun s hs i => (he s).mul (P.linear_deriv _ s hs i)) (P.flow_deriv _ hzx)
    (fun s hs i => mul_nonneg (exp_pos _).le (hy s hs i)) (P.flow_nonneg _ hzx) (by
      simp [l, E, y, P.linear_zero, P.flow_zero _ hzx]) (by
      intro s hs i
      have hs' : s ∈ Icc 0 P.B := ⟨hs.1.le, hs.2⟩
      have he1 : E s ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hz.le hM)) hs'.1)
      have hl0 : 0 ≤ l s i := mul_nonneg (exp_pos _).le (hy s hs' i)
      have hl : l s i ≤ z * H := (mul_le_of_le_one_left (hy s hs' i) he1).trans (hyH s hs' i)
      have hq : P.q s i * l s i ≤ z * M := by
        calc _ ≤ max P.Q 0 * (z * H) := mul_le_mul
               ((P.crowd_bounds s hs' i).2.trans (le_max_left _ _)) hl hl0 (le_max_right _ _)
             _ = z * M := by dsimp [M]; ring
      have hqq := mul_le_mul_of_nonneg_right hq hl0
      change dl s i ≤ (P.G s).mulVec (E s • y s) i - P.q s i * (l s i) ^ 2
      rw [Matrix.mulVec_smul]; dsimp [dl, l, Pi.smul_apply, smul_eq_mul] at *
      nlinarith only [hqq]) (fun _ _ _ => le_rfl)
  intro a ha i
  have hl := h a ha i
  have hu := P.flow_le_linear _ hzx a ha i
  simpa only [l, E, y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using And.intro hl hu

private lemma lin_int (x : ι → ℝ) (i : ι) :
    (∫ a in Ioo 0 P.B, P.m a i * (P.Y a).mulVec x i) = (nextGeneration P.B P.m P.Y).mulVec x i := by
  classical
  have hy (j : ι) : ContinuousOn (fun a => P.Y a i j) (Icc 0 P.B) := by
    simpa [Matrix.mulVec_single_one] using P.linear_cont (Pi.single j 1) i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, nextGeneration]
  have hg (j : ι) : IntegrableOn (fun a => P.m a i * P.Y a i j * x j) (Ioo 0 P.B) :=
    (((P.fertility_cont i).mul (hy j)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _
  rw [integral_finsetSum Finset.univ (fun j _ => hg j)]
  simp only [integral_mul_const]

private lemma int_fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P.B)) :
    IntegrableOn f (Ioo 0 P.B) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma newborn_int {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    IntegrableOn (fun a => P.m a i * P.Φ a x i) (Ioo 0 P.B) :=
  P.int_fun ((P.fertility_cont i).mul (P.flow_cont x hx i))

private lemma integral_sandwich {x : ι → ℝ} (hx : 0 ≤ x) :
    ∃ M : ℝ, ∀ z : ℝ, 0 < z → ∀ i, let R := (nextGeneration P.B P.m P.Y).mulVec x i
      exp (-(z * M) * P.B) * R ≤ newbornReturn P.B P.m P.Φ (z • x) i / z ∧
      newbornReturn P.B P.m P.Φ (z • x) i / z ≤ R := by
  obtain ⟨M, hM, hs⟩ := P.flow_sandwich x hx
  refine ⟨M, fun z hz i => ?_⟩; dsimp only
  let f (a : ℝ) := P.m a i * (P.Y a).mulVec x i
  have hf : IntegrableOn f (Ioo 0 P.B) := P.int_fun ((P.fertility_cont i).mul (P.linear_cont x i))
  have hzx : 0 ≤ z • x := fun i => mul_nonneg hz.le (hx i)
  rw [← P.lin_int x i, le_div_iff₀ hz, div_le_iff₀ hz]
  constructor
  · calc exp (-(z * M) * P.B) * (∫ a in Ioo 0 P.B, f a) * z =
          ∫ a in Ioo 0 P.B, (exp (-(z * M) * P.B) * z) * f a := by rw [integral_const_mul]; ring
         _ ≤ _ := by
           apply setIntegral_mono_on (hf.const_mul _) (P.newborn_int hzx i) measurableSet_Ioo
           intro a ha
           have ha' := Ioo_subset_Icc_self ha
           have hl := (hs z hz a ha' i).1
           have he := exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.2.le
             (neg_nonpos.mpr (mul_nonneg hz.le hM)))
           have hy := (P.flow_nonneg x hx a ha' i).trans (P.flow_le_linear x hx a ha' i)
           have h' := (mul_le_mul_of_nonneg_right he (mul_nonneg hz.le hy)).trans hl
           calc (exp (-(z * M) * P.B) * z) * f a =
                   P.m a i * (exp (-(z * M) * P.B) * (z * (P.Y a).mulVec x i)) := by
                       dsimp [f]; ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h' (P.fertility_nonneg a ha' i)
  · calc newbornReturn P.B P.m P.Φ (z • x) i ≤ ∫ a in Ioo 0 P.B, f a * z := by
           apply setIntegral_mono_on (P.newborn_int hzx i) (hf.mul_const z) measurableSet_Ioo
           intro a ha
           have ha' := Ioo_subset_Icc_self ha
           simpa [f, mul_assoc, mul_comm z] using mul_le_mul_of_nonneg_left (hs z hz a ha' i).2
             (P.fertility_nonneg a ha' i)
         _ = _ := integral_mul_const _ _

private lemma lin_nonneg {x : ι → ℝ} (hx : 0 ≤ x) {a : ℝ} (ha : a ∈ Icc 0 P.B) :
    0 ≤ (P.Y a).mulVec x := (P.flow_nonneg _ hx a ha).trans (P.flow_le_linear _ hx a ha)

private lemma positive_linear_return (hK : ∀ i j, 0 < nextGeneration P.B P.m P.Y i j)
    {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) (i : ι) :
    0 < (nextGeneration P.B P.m P.Y).mulVec x i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hK i k).le (hx k))
    ⟨j, Finset.mem_univ j, mul_pos (hK i j) (lt_of_le_of_ne (hx j) (Ne.symm hj))⟩

private lemma scale_weak {x : ι → ℝ} (hx : 0 ≤ x) {k : ℝ} (hk : 1 < k) :
    ∀ a ∈ Icc 0 P.B, P.Φ a (k • x) ≤ k • P.Φ a x := by
  have hk0 := zero_lt_one.trans hk
  have hkx : 0 ≤ k • x := fun i => mul_nonneg hk0.le (hx i)
  apply P.nonlinear_compare (fun a => P.Φ a (k • x)) (fun a => k • P.Φ a x)
    (fun a => P.vel a (P.Φ a (k • x))) (fun a => k • P.vel a (P.Φ a x)) (P.flow_cont _ hkx)
    (fun i => continuousOn_const.mul (P.flow_cont _ hx i)) (P.flow_deriv _ hkx)
    (fun a ha i => (P.flow_deriv _ hx a ha i).const_mul k) (P.flow_nonneg _ hkx)
    (fun a ha i => mul_nonneg hk0.le (P.flow_nonneg _ hx a ha i))
    (by rw [P.flow_zero _ hkx, P.flow_zero _ hx]) (fun _ _ _ => le_rfl)
  intro a ha i
  rw [Matrix.mulVec_smul]; dsimp only [vel, Pi.smul_apply, smul_eq_mul]
  have hq := P.q_nonneg ⟨ha.1.le, ha.2⟩ i
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hk0.le (sub_nonneg.mpr hk.le)) hq)
    (sq_nonneg (P.Φ a x i))]

private lemma scale_strict_at {x : ι → ℝ} (hx : 0 ≤ x) {k : ℝ} (hk : 1 < k)
    {a : ℝ} (ha : a ∈ Ioo 0 P.B) (i : ι) (hpos : 0 < P.Φ a x i) :
    P.Φ a (k • x) i < k * P.Φ a x i := by
  classical
  have hk0 := zero_lt_one.trans hk
  have hkx : 0 ≤ k • x := fun j => mul_nonneg hk0.le (hx j)
  have hw := P.scale_weak hx hk a (Ioo_subset_Icc_self ha)
  apply lt_of_le_of_ne (hw i)
  intro heq
  change P.Φ a (k • x) i = k * P.Φ a x i at heq
  let w (s : ℝ) := k • P.Φ s x - P.Φ s (k • x)
  have hwi : w a i = 0 := sub_eq_zero.mpr heq.symm
  have hmin : IsLocalMin (fun s => w s i) a := by
    filter_upwards [Icc_mem_nhds ha.1 ha.2] with s hs
    change w a i ≤ w s i
    rw [hwi]; exact sub_nonneg.mpr (P.scale_weak hx hk s hs i)
  have hd := hmin.hasDerivAt_eq_zero
    (((P.flow_deriv x hx a ⟨ha.1, ha.2.le⟩ i).const_mul k).sub
      (P.flow_deriv _ hkx a ⟨ha.1, ha.2.le⟩ i))
  have hG : 0 ≤ (P.G a).mulVec (w a) i := by
    apply Finset.sum_nonneg; intro j _
    by_cases h : i = j
    · subst j; simp [hwi]
    · exact mul_nonneg (P.metzler a (Ioo_subset_Icc_self ha) i j h) (sub_nonneg.mpr (hw j))
  simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hG
  rw [heq] at hd
  have hq := P.crowd_pos.trans_le (P.crowd_bounds a (Ioo_subset_Icc_self ha) i).1
  nlinarith only [hd, hG, mul_pos (mul_pos (mul_pos hk0 (sub_pos.mpr hk)) hq) (sq_pos_of_pos hpos)]

private lemma fertile_pos {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0)
    (hK : ∀ i j, 0 < nextGeneration P.B P.m P.Y i j) (i : ι) :
    ∃ a ∈ Ioo 0 P.B, 0 < P.m a i ∧ 0 < P.Φ a x i := by
  have H := P.positive_linear_return hK hx hx0 i
  rw [← P.lin_int] at H
  obtain ⟨M, _, hM⟩ := P.flow_sandwich x hx
  by_contra! hf
  have hzero : (∫ a in Ioo 0 P.B, P.m a i * (P.Y a).mulVec x i) = 0 := by
    calc _ = ∫ _ : ℝ in Ioo 0 P.B, (0 : ℝ) := by
           apply setIntegral_congr_fun measurableSet_Ioo; intro a ha
           change P.m a i * (P.Y a).mulVec x i = 0
           have hmi : 0 ≤ P.m a i := P.fertility_nonneg a (Ioo_subset_Icc_self ha) i
           rcases hmi.eq_or_lt with h | h
           · rw [← h, zero_mul]
           · have hφ := hf a ha h
             have hlow := (hM 1 zero_lt_one a (Ioo_subset_Icc_self ha) i).1
             simp only [one_smul, one_mul] at hlow
             have hY := P.lin_nonneg hx (Ioo_subset_Icc_self ha) i
             have : (P.Y a).mulVec x i = 0 := le_antisymm
               (nonpos_of_mul_nonpos_right (hlow.trans hφ) (exp_pos _)) hY
             rw [this, mul_zero]
         _ = 0 := by simp
  exact H.ne' hzero

private lemma int_lt {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P.B))
    (hg : ContinuousOn g (Icc 0 P.B)) (hle : ∀ a ∈ Ioc 0 P.B, f a ≤ g a)
    (hex : ∃ a ∈ Icc 0 P.B, f a < g a) :
    (∫ a in Ioo 0 P.B, f a) < ∫ a in Ioo 0 P.B, g a := by
  have hB := P.alpha_pos.trans P.alpha_lt
  simpa only [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hB hf hg hle hex

private lemma return_scale [Nonempty ι] (hK : ∀ i j, 0 < nextGeneration P.B P.m P.Y i j)
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (i : ι) : StrictAntiOn
      (fun t : ℝ => newbornReturn P.B P.m P.Φ (t • x) i / t) (Ioi 0) := by
  intro s hs t ht hst
  change 0 < s at hs; change 0 < t at ht
  let k := t / s
  have hk : 1 < k := (one_lt_div hs).mpr hst
  let v := s • x
  have hv (j : ι) : 0 < v j := mul_pos hs (hx j)
  have hv0 : v ≠ 0 := by intro he; obtain ⟨j⟩ := ‹Nonempty ι›; simpa [he] using hv j
  have hkv : k • v = t • x := by simp [v, k, smul_smul, div_mul_cancel₀ _ hs.ne']
  have htx : 0 ≤ t • x := fun j => (mul_pos ht (hx j)).le
  have hvn : 0 ≤ v := fun j => (hv j).le
  obtain ⟨a, ha, hma, hφ⟩ := P.fertile_pos hvn hv0 hK i
  have hcomp (z : ℝ) (hz : z ∈ Icc 0 P.B) : P.Φ z (t • x) i ≤ k * P.Φ z v i := by
    simpa only [hkv, Pi.smul_apply, smul_eq_mul] using P.scale_weak hvn hk z hz i
  have hstrict := P.scale_strict_at hvn hk ha i hφ
  rw [hkv] at hstrict
  have H := P.int_lt ((P.fertility_cont i).mul (P.flow_cont _ htx i))
    (continuousOn_const.mul ((P.fertility_cont i).mul (P.flow_cont _ hvn i)))
    (f := fun a => P.m a i * P.Φ a (t • x) i) (g := fun a => k * (P.m a i * P.Φ a v i)) (by
      intro z hz; have hz' : z ∈ Icc 0 P.B := ⟨hz.1.le, hz.2⟩
      linarith only [mul_le_mul_of_nonneg_left (hcomp z hz') (P.fertility_nonneg z hz' i),
        show P.m z i * (k * P.Φ z v i) = k * (P.m z i * P.Φ z v i) by ring])
    ⟨a, Ioo_subset_Icc_self ha, by
      linarith only [mul_lt_mul_of_pos_left hstrict hma,
        show P.m a i * (k * P.Φ a v i) = k * (P.m a i * P.Φ a v i) by ring]⟩
  rw [integral_const_mul] at H
  change newbornReturn P.B P.m P.Φ (t • x) i / t < newbornReturn P.B P.m P.Φ v i / s
  rw [div_lt_div_iff₀ ht hs]
  have HH := mul_lt_mul_of_pos_right H hs
  have hc (z : ℝ) : k * z * s = z * t := by dsimp [k]; field_simp
  simpa only [hc, newbornReturn] using HH

private lemma threshold_of_positive_matrix [Nonempty ι]
    (hK : ∀ i j, 0 < nextGeneration P.B P.m P.Y i j) :
    let F := newbornReturn P.B P.m P.Φ
    let r := spectralRadius ℂ ((nextGeneration P.B P.m P.Y).map Complex.ofReal)
    F 0 = 0 ∧ (r ≤ 1 → ∀ x, 0 ≤ x → F x = x → x = 0) ∧
      ((∃! x, 0 ≤ x ∧ x ≠ 0 ∧ F x = x) ↔ 1 < r) ∧
      (∀ x, 0 ≤ x → x ≠ 0 → F x = x → ∀ i, 0 < x i) := by
  apply stationary_newborn_threshold P.B P.m P.Y P.Φ hK
  · have hzero (a : ℝ) (ha : a ∈ Icc 0 P.B) : P.Φ a 0 = 0 := le_antisymm (by
      simpa using P.flow_le_linear 0 le_rfl a ha) (P.flow_nonneg 0 le_rfl a ha)
    funext i
    change (∫ a in Ioo 0 P.B, P.m a i * P.Φ a 0 i) = 0
    calc _ = ∫ _ : ℝ in Ioo 0 P.B, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo
           fun a ha => by simp [hzero a (Ioo_subset_Icc_self ha)]
         _ = 0 := by simp
  · intro x hx hn i
    obtain ⟨M, h⟩ := P.integral_sandwich hx
    have hl := (h 1 zero_lt_one i).1
    simp only [one_mul, one_smul, div_one] at hl
    exact (mul_pos (exp_pos _) (P.positive_linear_return hK hx hn i)).trans_le hl
  · intro x hx y hy hxy i
    apply setIntegral_mono_on (P.newborn_int hx i) (P.newborn_int hy i) measurableSet_Ioo
    exact fun a ha => mul_le_mul_of_nonneg_left (P.flow_mono hx hy hxy a (Ioo_subset_Icc_self ha) i)
      (P.fertility_nonneg a (Ioo_subset_Icc_self ha) i)
  · let H := exp (P.C * P.B) / (P.δ * P.α)
    refine ⟨fun i => ∫ a in Ioo 0 P.B, P.m a i * H, fun x hx i => ?_⟩
    apply setIntegral_mono_on (P.newborn_int hx i) ((P.int_fun (P.fertility_cont i)).mul_const H)
      measurableSet_Ioo
    intro a ha
    by_cases he : P.α ≤ a
    · exact mul_le_mul_of_nonneg_left (P.flow_cap x hx ⟨he,ha.2.le⟩ i)
        (P.fertility_nonneg a (Ioo_subset_Icc_self ha) i)
    · simp [P.fertility_early a ⟨ha.1.le, lt_of_not_ge he⟩]
  · exact P.return_scale hK
  · intro x hx i
    obtain ⟨M, h⟩ := P.integral_sandwich (fun i => (hx i).le)
    let R := (nextGeneration P.B P.m P.Y).mulVec x i
    have hcont : ContinuousAt (fun z : ℝ => exp (-(z * M) * P.B) * R) 0 := by fun_prop
    have hlim : Tendsto (fun z : ℝ => exp (-(z * M) * P.B) * R) (𝓝[>] 0) (𝓝 R) := by
      simpa only [zero_mul, neg_zero, exp_zero, one_mul] using
        hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz i).1
    · filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz i).2

private lemma linear_weight_mono {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    MonotoneOn (fun a => exp (P.C * a) * (P.Y a).mulVec x i) (Icc 0 P.B) := by
  classical
  let y (a : ℝ) := (P.Y a).mulVec x
  let E (a : ℝ) := exp (P.C * a)
  have hd (a : ℝ) : HasDerivAt E (P.C * E a) a := by
    convert (((hasDerivAt_id a).const_mul P.C).exp) using 1 <;> dsimp [E]; ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun a => P.C * E a * y a i +
    E a * (P.G a).mulVec (y a) i) (convex_Icc _ _)
    ((continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn.mul
      (P.linear_cont x i))
  · intro a ha
    rw [interior_Icc] at ha
    exact ((hd a).mul (P.linear_deriv x a ⟨ha.1,ha.2.le⟩ i)).hasDerivWithinAt
  · intro a ha; rw [interior_Icc] at ha
    have ha' := Ioo_subset_Icc_self ha
    have h : 0 ≤ ((P.G a + P.C • (1 : Matrix ι ι ℝ)).mulVec (y a)) i := by
      apply Finset.sum_nonneg; intro j _
      apply mul_nonneg _ (P.lin_nonneg hx ha' j)
      by_cases he : i = j
      · subst j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]; linarith [P.diag_le a ha' i]
      · simpa [Matrix.one_apply,he] using P.metzler a ha' i j he
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h
    linarith only [mul_nonneg (exp_pos _ : 0 < E a).le h,
      show E a * ((P.G a).mulVec (y a) i + P.C * y a i) =
        P.C * E a * y a i + E a * (P.G a).mulVec (y a) i by ring]

private lemma positive_entry (i j : ι) {β z : ℝ} (hβ : β ∈ Ioo 0 P.B)
    (hz : z ∈ Ioo β P.B) (hmz : 0 < P.m z i)
    (hr : ∀ l, Relation.ReflTransGen (fun k l => 0 < P.G β k l) i l) :
    0 < nextGeneration P.B P.m P.Y i j := by
  classical
  let x : ι → ℝ := Pi.single j 1
  have hx : 0 ≤ x := by intro k; simp [x, Pi.single_apply]; split <;> norm_num
  let y (a : ℝ) := (P.Y a).mulVec x
  have hβ' := Ioo_subset_Icc_self hβ
  have hB := P.alpha_pos.trans P.alpha_lt
  have hnn (a : ℝ) (ha : a ∈ Icc 0 P.B) : 0 ≤ y a := P.lin_nonneg hx ha
  have hkeep {l : ι} {s t : ℝ} (hs : s ∈ Icc 0 P.B) (ht : t ∈ Icc 0 P.B)
      (hst : s ≤ t) (hp : 0 < y s l) : 0 < y t l := by
    have h := P.linear_weight_mono hx l hs ht hst
    exact pos_of_mul_pos_right ((mul_pos (exp_pos _) hp).trans_le h) (exp_pos _).le
  have hj : 0 < y β j := hkeep ⟨le_rfl, hB.le⟩ hβ' hβ.1.le (by
    change 0 < (P.Y 0).mulVec x j
    rw [P.linear_zero]; simp [x])
  have hi : 0 < y β i := by
    apply lt_of_le_of_ne (hnn β hβ' i)
    intro hzero
    have propagate (k l : ι) (hk : 0 = y β k) (hkl : 0 < P.G β k l) : 0 = y β l := by
      have hmin : IsLocalMin (fun a => y a k) β := by
        filter_upwards [Icc_mem_nhds hβ.1 hβ.2] with a ha
        change y β k ≤ y a k; rw [← hk]; exact hnn a ha k
      have he := hmin.hasDerivAt_eq_zero (P.linear_deriv x β ⟨hβ.1,hβ.2.le⟩ k)
      have hs (v : ι) : 0 ≤ P.G β k v * y β v := by
        by_cases h : k = v
        · subst v; rw [← hk, mul_zero]
        · exact mul_nonneg (P.metzler β hβ' k v h) (hnn β hβ' v)
      have hsl := Finset.single_le_sum (f := fun v => P.G β k v * y β v)
        (fun v (_ : v ∈ Finset.univ) => hs v) (Finset.mem_univ l)
      change P.G β k l * y β l ≤ (P.G β).mulVec (y β) k at hsl
      rw [he] at hsl
      exact le_antisymm (hnn β hβ' l) (nonpos_of_mul_nonpos_right hsl hkl)
    have H (l : ι) (path : Relation.ReflTransGen (fun k l => 0 < P.G β k l) i l) : 0 = y β l := by
      induction path with
      | refl => exact hzero
      | tail _ h ih => exact propagate _ _ ih h
    exact hj.ne (H j (hr j))
  have hz' : z ∈ Icc 0 P.B := ⟨(hβ.1.trans hz.1).le,hz.2.le⟩
  have hp := hkeep hβ' hz' hz.1.le hi
  have h := P.int_lt (f := fun _ => 0) (g := fun a => P.m a i * y a i) continuousOn_const
    ((P.fertility_cont i).mul (P.linear_cont x i)) (fun a ha => mul_nonneg
      (P.fertility_nonneg a ⟨ha.1.le,ha.2⟩ i) (hnn a ⟨ha.1.le,ha.2⟩ i)) ⟨z,hz',mul_pos hmz hp⟩
  simpa [y, x, Matrix.mulVec_single_one, nextGeneration] using h

/-- For connected finite patches with logistic within-age competition, the fertility-weighted
characteristic equation has only the zero nonnegative newborn vector at or below unit net
reproduction, and exactly one nonzero nonnegative newborn vector above it. Every coordinate of
any such nonzero vector is strictly positive. The net reproductive rate is the spectral radius of
the complexification of the matrix of fertility-weighted linear age responses integrated on
`(0,B)`. No lifetime reproduction claim is made for a population with further fertile ages.
Hypotheses: the patch set is finite and nonempty.
Hypotheses: `P` is a logistic fertility window as defined in `LogisticWindow`: bounded Metzler
 row sums, diagonal bounded below, quadratic mortality uniformly bounded above and away from zero
 on the fertile window, continuous nonnegative fertility zero before positive age `α`, and the
 nonnegative logistic and linear age characteristics solving their respective initial problems.
Hypotheses: for every patch `i` there are ages `0 < β < z < B` with `mᵢ(z) > 0`, such that every
 patch is reachable from `i` in the row graph of positive entries of `G(β)`.
Sources: Kozlov, Radosavljevic, Tkachev and Wennergren, doi:10.1007/s00285-021-01701-3,
 §§2.1–2.2, (H6), (8), Theorem B; arXiv:1608.04492v1, §3, (7), Theorem 1. -/
theorem stationary_dichotomy [Nonempty ι] (haccess : ∀ i, ∃ β ∈ Ioo 0 P.B,
    ∃ z ∈ Ioo β P.B, 0 < P.m z i ∧ ∀ j, Relation.ReflTransGen (fun k l => 0 < P.G β k l) i j) :
    let F := newbornReturn P.B P.m P.Φ
    let r := spectralRadius ℂ ((nextGeneration P.B P.m P.Y).map Complex.ofReal)
    F 0 = 0 ∧ (r ≤ 1 → ∀ x, 0 ≤ x → F x = x → x = 0) ∧
      ((∃! x, 0 ≤ x ∧ x ≠ 0 ∧ F x = x) ↔ 1 < r) ∧
      (∀ x, 0 ≤ x → x ≠ 0 → F x = x → ∀ i, 0 < x i) := by
  apply P.threshold_of_positive_matrix
  intro i j
  obtain ⟨β, hβ, z, hz, hm, hr⟩ := haccess i
  exact P.positive_entry i j hβ hz hm hr

end LogisticWindow
end AgeStructuredPatch
