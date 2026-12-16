/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.CellAverages
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.Continuous
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.TimeGrid
public import MathlibExt.Analysis.FunctionalAnalysis.EhrlingInequality

/-!
# Compactness of time trajectories in finite-exponent Bochner spaces
-/

@[expose] public section

namespace AubinLionsSimon

section

open MeasureTheory Filter
open scoped ENNReal

variable {A X Y Z : Type*} [MeasurableSpace A] {μ : Measure A} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **A pointwise norm comparison passes to Lebesgue spaces.**
Let $\mu$ be a measure, $1\le p\le\infty$, $i:X\to Y$, $j:X\to Z$ continuous linear maps of
real normed spaces, and $\varepsilon,C\ge0$. If $\Vert ix\Vert\le \varepsilon\Vert
x\Vert+C\Vert jx\Vert$ for every $x\in X$, then $\Vert i\circ u\Vert_{L^p}\le\varepsilon\Vert
u\Vert_{L^p}+C\Vert j\circ u\Vert_{L^p}$ for every $u\in L^p(\mu;X)$.

Derived here.
-/
theorem norm_compLp_le_of_spatial_comparison (i : X →L[ℝ] Y) (j : X →L[ℝ] Z)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (h : ∀ x, ‖i x‖ ≤ ε * ‖x‖ + C * ‖j x‖)
    (u : Lp X p μ) :
    ‖i.compLp u‖ ≤ ε * ‖u‖ + C * ‖j.compLp u‖ := by
  let U : Lp ℝ p μ := (lipschitzWith_one_norm (E := X)).compLp norm_zero u
  let V : Lp ℝ p μ := (lipschitzWith_one_norm (E := Z)).compLp norm_zero (j.compLp u)
  have hU := (lipschitzWith_one_norm (E := X)).coeFn_compLp norm_zero u
  have hV := (lipschitzWith_one_norm (E := Z)).coeFn_compLp norm_zero (j.compLp u)
  have hUn : ‖U‖ ≤ ‖u‖ := by
    simpa only [U, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_norm (E := X)).norm_compLp_le norm_zero u
  have hVn : ‖V‖ ≤ ‖j.compLp u‖ := by
    simpa only [V, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_norm (E := Z)).norm_compLp_le norm_zero (j.compLp u)
  calc
    _ ≤ ‖ε • U + C • V‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hU, hV, i.coeFn_compLp u, j.coeFn_compLp u, Lp.coeFn_smul ε U,
        Lp.coeFn_smul C V, Lp.coeFn_add (ε • U) (C • V)] with t htU htV hti htj hεt hCt hsum
      change U t = ‖u t‖ at htU
      change V t = ‖(j.compLp u) t‖ at htV
      simp only [Pi.add_apply] at hsum
      simp only [Pi.smul_apply] at hεt hCt
      rw [hti, hsum, hεt, hCt, htU, htV, htj, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact h (u t)
    _ ≤ ‖ε • U‖ + ‖C • V‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hε, Real.norm_of_nonneg hC]
      exact add_le_add (mul_le_mul_of_nonneg_left hUn hε) (mul_le_mul_of_nonneg_left hVn hC)

end

section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff

variable {X₀ X X₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  {T : ℝ}

local notation "μT" => volume.restrict (Ioo 0 T)

omit [NormedSpace ℝ X₁] [CompleteSpace X₁] in
/-- **Hölder bound on the whole time interval.**
For $T>0$, $1\le q\le\infty$, a normed additive commutative group $X_1$ and
$v\in L^q((0,T);X_1)$, $\int_{(0,T)}\Vert v(t)\Vert\,dt\le T^{1-1/q}\Vert v\Vert_{L^q}$,
with $1/\infty=0$.

Derived here.
-/
theorem integral_norm_le_duration_mul_norm_Lp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hT : 0 < T) (v : Lp X₁ q μT) :
    (∫ t, ‖v t‖ ∂μT) ≤ T ^ (1 - 1 / q.toReal) * ‖v‖ := by
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  have h := integral_norm_timeCell_le (T := T) (s := 0) (t := T) le_rfl hT.le le_rfl v
  simpa only [sub_zero] using h

/-- **Fine grids make a power of the width small.**
For real $T>0$, $a>0$, $\varepsilon>0$ and arbitrary $A\in\mathbb R$, there is $n\in\mathbb N$
with $A(T/(n+1))^a<\varepsilon$.

Derived here.
-/
theorem exists_timeGridWidth_rpow_lt (hT : 0 < T) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (A : ℝ) : ∃ n, A * timeGridWidth T n ^ a < ε := by
  have hc : ContinuousAt (fun x : ℝ => A * x ^ a) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hn' : T < ((n + 1 : ℕ) : ℝ) * δ := by
    have hm : T / δ < ((n + 1 : ℕ) : ℝ) := hn.trans_le (by exact_mod_cast Nat.le_succ n)
    exact (div_lt_iff₀ hδ).mp hm
  have hd : timeGridWidth T n < δ :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
      (by rwa [mul_comm])
  have hz := h (show dist (timeGridWidth T n) 0 < δ from by
    simpa [Real.dist_eq, abs_of_nonneg (timeGridWidth_pos hT n).le] using hd)
  refine ⟨n, ?_⟩
  have H : |A * timeGridWidth T n ^ a| < ε := by
    simpa only [Real.dist_eq, Real.zero_rpow ha.ne', mul_zero, sub_zero] using hz
  exact (le_abs_self _).trans_lt H

/-- **Aubin–Lions–Simon compactness, finite exponent.** Let $X_0$, $X$, $X_1$ be real Banach
spaces, $i_0 \colon X_0 \to X$ an injective compact continuous linear map, $i_1 \colon X \to
X_1$ an injective continuous linear map, $T > 0$, $1 \le p < \infty$ and $1 \le q \le \infty$.
Let $F$ be a bounded subset of $L^p((0, T); X_0)$ and $D \colon L^p((0, T); X_0) \to L^q((0,
T); X_1)$ a map with $D(F)$ bounded such that, for every $u \in F$ and every smooth compactly
supported $\varphi \colon \mathbb{R} \to \mathbb{R}$ vanishing outside $(0,T)$, $\int_0^T
\varphi'(t)\, i_1(i_0(u(t)))\, dt = -\int_0^T \varphi(t)\, D(u)(t)\, dt$. Then $\{i_0 \circ u
: u \in F\}$ has compact closure in $L^p((0, T); X)$.

Source: Jacques Simon, "Compact sets in the space $L^p(0,T;B)$",
*Annali di Matematica Pura ed Applicata* 146 (1987), 65–96, §8, Corollary 4, p. 85.
The weak-derivative and representative formulations are derived here.
-/
theorem compactness_finite_exponent
    (i₀ : X₀ →L[ℝ] X) (i₁ : X →L[ℝ] X₁)
    (h₀ : IsCompactOperator (i₀ : X₀ → X)) (hi₀ : Function.Injective i₀)
    (hi₁ : Function.Injective i₁)
    (hT : 0 < T) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    {F : Set (Lp X₀ p μT)} {D : Lp X₀ p μT → Lp X₁ q μT}
    (hF : Bornology.IsBounded F) (hDb : Bornology.IsBounded (D '' F))
    (hD : ∀ u ∈ F, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • i₁ (i₀ (u t)) ∂μT) = -(∫ t, φ t • D u t ∂μT)) :
    IsCompact (closure (i₀.compLp '' F)) := by
  let : IsFiniteMeasure μT := ⟨by simp [Real.volume_Ioo]⟩
  let j := i₁.comp i₀
  have hp₀ : p ≠ 0 := ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le Fact.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hF
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have huR (u : Lp X₀ p μT) (hu : u ∈ F) : ‖u‖ ≤ R := (hR₀ u hu).trans (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hDb
  let B := T ^ (1 - 1 / q.toReal) * max M₀ 0
  have huB (u : Lp X₀ p μT) (hu : u ∈ F) : (∫ t, ‖D u t‖ ∂μT) ≤ B := by
    exact (integral_norm_le_duration_mul_norm_Lp hT (D u)).trans
      (mul_le_mul_of_nonneg_left ((hM₀ _ ⟨u, hu, rfl⟩).trans (le_max_left _ _))
        (Real.rpow_nonneg hT.le _))
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let η := ε / (8 * (R + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨C, hC, hc⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.EhrlingInequalityWanted.ehrling_inequality
      i₀ i₁ h₀ hi₀ hi₁ η hη
  obtain ⟨n, hn⟩ := exists_timeGridWidth_rpow_lt hT
    (div_pos zero_lt_one hr) (show 0 < ε / 4 by positivity) (C * B)
  have hηR : η * (R + R) ≤ ε / 4 := by
    change ε / (8 * (R + 1)) * (R + R) ≤ ε / 4
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hclose (u : Lp X₀ p μT) (hu : u ∈ F) :
      dist (i₀.compLp u) (i₀.compLp (gridAverage n u)) < ε / 2 := by
    let w := gridAverage n u
    have hweak := norm_compLp_sub_gridAverage_le hT hp n j u
      ((Lp.memLp (D u)).integrable Fact.out) (hD u hu)
    have hweak' : ‖j.compLp (u - w)‖ ≤ timeGridWidth T n ^ (1 / p.toReal) * B :=
      hweak.trans (mul_le_mul_of_nonneg_left (huB u hu)
        (Real.rpow_nonneg (timeGridWidth_pos hT n).le _))
    have hstrong : ‖u - w‖ ≤ R + R :=
      (norm_sub_le _ _).trans (add_le_add (huR u hu) ((norm_gridAverage_le hT hp n u).trans
        (huR u hu)))
    change dist (i₀.compLp u) (i₀.compLp w) < ε / 2
    rw [dist_eq_norm]
    change ‖i₀.compLpL p μT u - i₀.compLpL p μT w‖ < _
    rw [← map_sub]
    refine (norm_compLp_le_of_spatial_comparison i₀ j hη.le hC.le hc (u - w)).trans_lt ?_
    have h1 := (mul_le_mul_of_nonneg_left hstrong hη.le).trans hηR
    have h2 := mul_le_mul_of_nonneg_left hweak' hC.le
    have h3 : C * (timeGridWidth T n ^ (1 / p.toReal) * B) < ε / 4 := by
      convert hn using 1; ring
    linarith
  have hcompact := isCompact_closure_compLp_gridAverage hT n i₀ h₀ hF
  obtain ⟨S, hSfin, hScover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded
    (ε / 2) (by positivity)
  refine ⟨S, hSfin, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hw := hScover (subset_closure ⟨u, hu, rfl⟩)
  rcases mem_iUnion₂.mp hw with ⟨x, hx, hdist⟩
  exact mem_iUnion₂.mpr ⟨x, hx, (dist_triangle _ _ _).trans_lt
    (by simpa only [add_halves] using add_lt_add (hclose u hu) (Metric.mem_ball.mp hdist))⟩

end

end AubinLionsSimon
