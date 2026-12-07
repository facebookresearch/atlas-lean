/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.MountainPass` — mountain_pass
(manifest `manifests/problems/mountain_pass.toml`, rev 1, submitter Kim Morrison,
status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: took the statement and definitions unchanged
from lean-eval's `mountain_pass` problem, placed them in the
`MathlibExt.Analysis.MountainPassWanted` namespace, and added a proof.
Source: A. Ambrosetti and P.H. Rabinowitz,
'Dual variational methods in critical point theory and applications',
J. Funct. Anal. 14 (1973) 349–381. Listed as §119 in O. Knill,
*Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.Analysis.Variational.EkelandCaristi
import Mathlib

/-!
# Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973)

A `C¹` functional `f` on a real Banach space `E` satisfying the
Palais–Smale compactness condition and having a *mountain range*
geometry separating two points `a, b` admits a critical point at the
mini-max level `c = inf_γ sup_t f(γ t)`, and `c ≥ ε > 0`.
Every path crosses the mountain range, giving the lower bound. Ekeland's
variational principle for the path maximum supplies almost-minimal paths.
A continuous partition of unity combines descent directions along each path;
uniform continuity and the mean value theorem turn them into a competing path.
The resulting approximate critical sequence converges along a subsequence by
Palais–Smale, and continuity of the functional and its derivative gives the
critical point.

Source: A. Ambrosetti and P.H. Rabinowitz, 'Dual variational methods in critical point theory and
applications', J. Funct. Anal. 14 (1973) 349–381. Listed as §119 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `mountain_pass`.

Knill writes the far point condition as "`f(b) ≤ 0` for some `|b| > ε`".
The radius of the sphere is `r`, not `ε`, so `|b| > ε` is a
transcription slip for `r < ‖b − a‖`. The faithful condition encoded
here is the translated Ambrosetti–Rabinowitz geometry: `f a = 0`,
`f ≥ ε` on `Metric.sphere a r`, and `r < ‖b − a‖`.
-/

@[expose] public section

namespace MathlibExt.Analysis.MountainPassWanted
namespace Analysis
namespace MountainPassProblem

open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Critical point.** Let $E$ be a real Banach space and $f : E \to \mathbb{R}$. A point
$x \in E$ is a critical point of $f$ when the Fréchet derivative of $f$ at $x$ vanishes,
$f'(x) = 0$. Here $f'(x)$ is taken to be $0$ when $f$ is not differentiable at $x$, so such
points are critical as well. -/
def IsCriticalPoint (f : E → ℝ) (x : E) : Prop :=
  fderiv ℝ f x = 0

/-- **Palais–Smale condition.** Let $E$ be a real Banach space. A function $f : E \to \mathbb{R}$
satisfies the Palais–Smale condition when every sequence $(u_k)$ in $E$ such that $(f(u_k))$ is
bounded and the Fréchet derivatives $f'(u_k)$ tend to $0$ in operator norm has a subsequence
converging in $E$. Here $f'(x)$ is taken to be $0$ at points where $f$ is not differentiable. -/
def PalaisSmale (f : E → ℝ) : Prop :=
  ∀ u : ℕ → E, (∃ M : ℝ, ∀ k, |f (u k)| ≤ M) →
      Filter.Tendsto (fun k => fderiv ℝ f (u k)) Filter.atTop (nhds 0) →
      ∃ (x : E) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x)

/-- **Mountain range.** Let $E$ be a real Banach space, $f : E \to \mathbb{R}$, $a, b \in E$ and
$\varepsilon, r \in \mathbb{R}$. The points $a$ and $b$ are separated by a mountain range of $f$
at height $\varepsilon$ and radius $r$ when $f(a) = 0$, $\varepsilon > 0$, $r > 0$,
$f(y) \ge \varepsilon$ for every $y \in E$ with $\|y - a\| = r$, $\|b - a\| > r$ and
$f(b) \le 0$. -/
def MountainRange (f : E → ℝ) (a b : E) (ε r : ℝ) : Prop :=
  f a = 0 ∧ 0 < ε ∧ 0 < r ∧
    (∀ y ∈ Metric.sphere a r, ε ≤ f y) ∧ r < ‖b - a‖ ∧ f b ≤ 0

/-- **Mountain pass level.** Let $E$ be a real Banach space, $f : E \to \mathbb{R}$ and
$a, b \in E$. The mountain pass level of $f$ between $a$ and $b$ is
$$
c = \inf_{\gamma} \sup_{t \in [0, 1]} f(\gamma(t)),
$$
the infimum taken over all continuous paths $\gamma : [0, 1] \to E$ with $\gamma(0) = a$ and
$\gamma(1) = b$. Suprema and infima are taken in $\mathbb{R}$, where a family that is unbounded
on the relevant side has supremum or infimum $0$ by convention. -/
noncomputable def mountainPassLevel (f : E → ℝ) (a b : E) : ℝ :=
  ⨅ γ : Path a b, ⨆ t : I, f (γ t)

private theorem path_max_lower_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : Continuous f) {a b : F} {ε r : ℝ}
    (hmr : MountainRange f a b ε r) (γ : Path a b) : ε ≤ ⨆ t : I, f (γ t) := by
  have hcont : Continuous fun t : I => ‖γ t - a‖ :=
    (γ.continuous.sub continuous_const).norm
  have hr : r ∈ Set.Icc (‖γ 0 - a‖) (‖γ 1 - a‖) := by
    simpa only [γ.source, γ.target, sub_self, norm_zero, Set.mem_Icc] using
      And.intro hmr.2.2.1.le hmr.2.2.2.2.1.le
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hcont hr
  have hsphere : γ t ∈ Metric.sphere a r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    exact ht
  exact (hmr.2.2.2.1 _ hsphere).trans
    (le_ciSup (isCompact_range (hf.comp γ.continuous)).bddAbove t)

private theorem mountain_pass_lower_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : Continuous f) {a b : F} {ε r : ℝ}
    (hmr : MountainRange f a b ε r) : ε ≤ mountainPassLevel f a b := by
  let : Nonempty (Path a b) := ⟨PathConnectedSpace.somePath a b⟩
  exact le_ciInf (path_max_lower_bound hf hmr)

private theorem almost_minimal_path
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : Continuous f) {a b : F} {ε r : ℝ}
    (hmr : MountainRange f a b ε r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : Path a b, (⨆ t : I, f (γ t)) ≤ mountainPassLevel f a b + δ ∧
      ∀ η : Path a b, η ≠ γ →
        (⨆ t : I, f (γ t)) < (⨆ t : I, f (η t)) +
          δ * dist γ.toContinuousMap η.toContinuousMap := by
  let S : Set C(I, F) := {γ | γ 0 = a ∧ γ 1 = b}
  have hS : IsClosed S :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      (isClosed_eq (continuous_eval_const 1) continuous_const)
  let : CompleteSpace S := hS.completeSpace_coe
  let toPath : S → Path a b := fun γ => ⟨γ.1, γ.2.1, γ.2.2⟩
  let G : S → ℝ := fun γ => ⨆ t : I, f (γ.1 t)
  have hG : LowerSemicontinuous G :=
    lowerSemicontinuous_ciSup
      (fun γ : S => (isCompact_range (hf.comp γ.1.continuous)).bddAbove)
      (fun t : I =>
        (hf.comp ((continuous_eval_const t).comp continuous_subtype_val)).lowerSemicontinuous)
  have hbounded : BddBelow (Set.range G) :=
    ⟨ε, by rintro _ ⟨γ, rfl⟩; exact path_max_lower_bound hf hmr (toPath γ)⟩
  let : Nonempty (Path a b) := ⟨PathConnectedSpace.somePath a b⟩
  have hb : BddBelow (Set.range fun γ : Path a b => ⨆ t : I, f (γ t)) :=
    ⟨ε, by rintro _ ⟨γ, rfl⟩; exact path_max_lower_bound hf hmr γ⟩
  obtain ⟨γ₀, hγ₀⟩ := (ciInf_lt_iff hb).mp
    (lt_add_of_pos_right (mountainPassLevel f a b) hδ)
  let x₀ : S := ⟨γ₀.toContinuousMap, γ₀.source, γ₀.target⟩
  have hx₀ : ∀ x : S, G x₀ ≤ G x + δ := by
    intro x
    have hx : mountainPassLevel f a b ≤ G x := ciInf_le hb (toPath x)
    have hv : G x₀ < mountainPassLevel f a b + δ := hγ₀
    linarith
  obtain ⟨γ, hγ, _, hvar⟩ :=
    MetaMathlibExt.ekeland_variational_principle_general hG hbounded hδ hx₀
  refine ⟨toPath γ, hγ.trans hγ₀.le, ?_⟩
  intro η hη
  let y : S := ⟨η.toContinuousMap, η.source, η.target⟩
  have hne : y ≠ γ := by
    intro h
    apply hη
    exact congrArg toPath h
  exact hvar y hne

private theorem continuous_descent_direction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 1 f) {a b : F} (γ : Path a b)
    {m δ : ℝ} (hm : 0 < m) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hgrad : ∀ t : I, f (γ t) = m → 4 * δ < ‖fderiv ℝ f (γ t)‖) :
    ∃ V : C(I, F), V 0 = 0 ∧ V 1 = 0 ∧
      (∀ t, ‖V t‖ ≤ 1) ∧
      ∀ t, f (γ t) = m → fderiv ℝ f (γ t) (V t) < -(4 * δ) := by
  classical
  let K : Set I := {t | f (γ t) = m}
  let B := {v : F // ‖v‖ < 1}
  let v : Option B → F := fun i => match i with
    | none => 0
    | some w => w.1
  let U : Option B → Set I := fun i => match i with
    | none => Kᶜ
    | some w => {t | fderiv ℝ f (γ t) w.1 < -(4 * δ) ∧ t ≠ 0 ∧ t ≠ 1}
  have hD : Continuous fun t : I => fderiv ℝ f (γ t) :=
    (hf.continuous_fderiv (by norm_num)).comp γ.continuous
  have hK : IsClosed K := isClosed_eq (hf.continuous.comp γ.continuous) continuous_const
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | w)
    · exact hK.isOpen_compl
    · exact (isOpen_lt (hD.clm_apply continuous_const) continuous_const).inter
        (isOpen_ne.inter
          isOpen_ne)
  have hcover : Set.univ ⊆ ⋃ i, U i := by
    intro t _
    by_cases ht : t ∈ K
    · have hends : t ≠ 0 ∧ t ≠ 1 := by
        constructor
        · intro h
          have ht' : f (γ t) = m := ht
          rw [h, γ.source] at ht'
          linarith
        · intro h
          have ht' : f (γ t) = m := ht
          rw [h, γ.target] at ht'
          linarith
      obtain ⟨w, hw, hDw⟩ :=
        (fderiv ℝ f (γ t)).exists_lt_apply_of_lt_opNorm (hgrad t ht)
      have hdir : ∃ w : B, fderiv ℝ f (γ t) w.1 < -(4 * δ) := by
        rcases (lt_abs.mp (by simpa only [Real.norm_eq_abs] using hDw)) with hpos | hneg
        · refine ⟨⟨-w, by simpa only [norm_neg] using hw⟩, ?_⟩
          simp only [map_neg]
          linarith
        · refine ⟨⟨w, hw⟩, ?_⟩
          linarith
      obtain ⟨w, hw⟩ := hdir
      exact Set.mem_iUnion.mpr ⟨some w, hw, hends⟩
    · exact Set.mem_iUnion.mpr ⟨none, ht⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  let V : C(I, F) :=
    ⟨fun t => ∑ᶠ i, ρ i t • v i,
      ρ.continuous_finsum_smul (fun _ _ _ => continuous_const.continuousAt)⟩
  have hzero : ∀ t : I, (t = 0 ∨ t = 1) → V t = 0 := by
    intro t ht
    change (∑ᶠ i, ρ i t • v i) = 0
    suffices h : ∀ i, ρ i t • v i = 0 by simp only [h, finsum_zero]
    intro i
    cases i with
    | none => exact smul_zero _
    | some w =>
      have hz : ρ (some w) t = 0 := by
        by_contra hn
        have hu := hρ (some w) (subset_tsupport _ (Function.mem_support.mpr hn))
        rcases ht with rfl | rfl
        · exact hu.2.1 rfl
        · exact hu.2.2 rfl
      exact hz ▸ zero_smul ℝ (v (some w))
  refine ⟨V, hzero 0 (Or.inl rfl), hzero 1 (Or.inr rfl), ?_, ?_⟩
  · intro t
    have hball : V t ∈ Metric.closedBall (0 : F) 1 :=
      ρ.finsum_smul_mem_convex (g := fun i _ => v i) (Set.mem_univ t)
        (fun i _ => by
          cases i with
          | none => simp only [v, Metric.mem_closedBall, dist_self]; norm_num
          | some w => simpa only [v, Metric.mem_closedBall, dist_zero_right] using w.2.le)
        (convex_closedBall (0 : F) 1)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  · intro t ht
    have hhalf : V t ∈ {w : F | fderiv ℝ f (γ t) w < -(4 * δ)} := by
      change (∑ᶠ i, ρ i t • v i) ∈ {w : F | fderiv ℝ f (γ t) w < -(4 * δ)}
      apply ρ.finsum_smul_mem_convex (g := fun i _ => v i) (Set.mem_univ t)
      · rintro (_ | w) hn
        · have hu := hρ none (subset_tsupport _ (Function.mem_support.mpr hn))
          exact (hu ht).elim
        · exact (hρ (some w) (subset_tsupport _ (Function.mem_support.mpr hn))).1
      · exact (convex_Iio (-(4 * δ))).linear_preimage (fderiv ℝ f (γ t)).toLinearMap
    exact hhalf

private theorem uniform_descent
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 1 f) {a b : F} (γ : Path a b) (V : C(I, F))
    {m δ : ℝ} (hδ : 0 < δ) (hmax : ∀ t, f (γ t) ≤ m)
    (hdesc : ∀ t, f (γ t) = m → fderiv ℝ f (γ t) (V t) < -(4 * δ)) :
    ∃ s : ℝ, 0 < s ∧ ∀ t, f (γ t + s • V t) ≤ m - 2 * δ * s := by
  let H : ℝ × I → ℝ := fun p => f (γ p.2 + p.1 • V p.2)
  let D : ℝ × I → ℝ := fun p => fderiv ℝ f (γ p.2 + p.1 • V p.2) (V p.2)
  have hc : Continuous fun p : ℝ × I => γ p.2 + p.1 • V p.2 :=
    (γ.continuous.comp continuous_snd).add
      (continuous_fst.smul (V.continuous.comp continuous_snd))
  have hH : Continuous H := hf.continuous.comp hc
  have hD : Continuous D :=
    ((hf.continuous_fderiv (by norm_num)).comp hc).clm_apply (V.continuous.comp continuous_snd)
  have hD0 : Continuous fun t : I => D (0, t) :=
    hD.comp (continuous_const.prodMk continuous_id)
  let A : Set I := {t | -(3 * δ) ≤ D (0, t)}
  have hA : IsCompact A := by
    simpa only [Set.univ_inter] using isCompact_univ.inter_right
      (isClosed_le (f := fun _ : I => -(3 * δ)) continuous_const hD0)
  have hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ A, f (γ t) ≤ m - κ := by
    by_cases hne : A.Nonempty
    · obtain ⟨t₀, ht₀, htop⟩ := hA.exists_isMaxOn hne (hf.continuous.comp γ.continuous).continuousOn
      have hlt : f (γ t₀) < m := by
        apply lt_of_le_of_ne (hmax t₀)
        intro h
        have hbad : -(3 * δ) ≤ fderiv ℝ f (γ t₀) (V t₀) := by
          simpa only [A, Set.mem_ofPred_eq, D, zero_smul, add_zero] using ht₀
        have hd := hdesc t₀ h
        linarith
      refine ⟨m - f (γ t₀), sub_pos.mpr hlt, ?_⟩
      intro t ht
      have hle : f (γ t) ≤ f (γ t₀) := htop ht
      linarith
    · exact ⟨1, zero_lt_one, fun t ht => (hne ⟨t, ht⟩).elim⟩
  obtain ⟨κ, hκ, hgap⟩ := hgap
  let Q : Set (ℝ × I) := Set.Icc 0 1 ×ˢ Set.univ
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_univ
  obtain ⟨ρH, hρH, hHU⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous hH.continuousOn) (κ / 2) (by positivity)
  obtain ⟨ρD, hρD, hDU⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous hD.continuousOn) δ hδ
  let s : ℝ := min (min (min 1 ρH) ρD) (κ / (4 * δ)) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    have h := min_le_left (min (min 1 ρH) ρD) (κ / (4 * δ))
    have h1 := min_le_left (min 1 ρH) ρD
    have h2 := min_le_left (1 : ℝ) ρH
    dsimp [s]
    linarith
  have hsH : s < ρH := by
    have h := min_le_left (min (min 1 ρH) ρD) (κ / (4 * δ))
    have h1 := min_le_left (min 1 ρH) ρD
    have h2 := min_le_right (1 : ℝ) ρH
    dsimp [s]
    linarith
  have hsD : s < ρD := by
    have h := min_le_left (min (min 1 ρH) ρD) (κ / (4 * δ))
    have h1 := min_le_right (min 1 ρH) ρD
    dsimp [s]
    linarith
  have hsk : 2 * δ * s ≤ κ / 2 := by
    have h := min_le_right (min (min 1 ρH) ρD) (κ / (4 * δ))
    have hpos : 0 < κ / (4 * δ) := by positivity
    have h' : s ≤ κ / (4 * δ) := by dsimp [s]; linarith
    have h'' := (le_div_iff₀ (by positivity : 0 < 4 * δ)).mp h'
    linarith
  have hdist : ∀ t : I, ∀ u : ℝ, 0 ≤ u → u ≤ s → dist (u, t) (0, t) = u := by
    intro t u hu _
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hu]
    exact max_eq_left hu
  have hpert : ∀ t, |H (s, t) - f (γ t)| < κ / 2 := by
    intro t
    have h := hHU (s, t) ⟨⟨hs.le, hs1⟩, Set.mem_univ t⟩
      (0, t) ⟨⟨le_refl 0, zero_le_one⟩, Set.mem_univ t⟩
      (by rw [hdist t s hs.le le_rfl]; exact hsH)
    simpa only [Real.dist_eq, H, zero_smul, add_zero] using h
  have hDbound : ∀ t, t ∉ A → ∀ u ∈ Set.Icc 0 s, D (u, t) ≤ -(2 * δ) := by
    intro t ht u hu
    have h := hDU (u, t) ⟨⟨hu.1, hu.2.trans hs1⟩, Set.mem_univ t⟩
      (0, t) ⟨⟨le_refl 0, zero_le_one⟩, Set.mem_univ t⟩
      (by rw [hdist t u hu.1 hu.2]; exact hu.2.trans_lt hsD)
    have hd0 : D (0, t) < -(3 * δ) := lt_of_not_ge ht
    rw [Real.dist_eq] at h
    have hh := (abs_lt.mp h).2
    linarith
  have hderiv : ∀ u t, HasDerivAt (fun z : ℝ => H (z, t)) (D (u, t)) u := by
    intro u t
    have hl : HasDerivAt (fun z : ℝ => γ t + z • V t) (V t) u := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const (V t)).const_add (γ t)
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt u hl
  refine ⟨s, hs, ?_⟩
  intro t
  by_cases ht : t ∈ A
  · have hp := (abs_lt.mp (hpert t)).2
    have hg := hgap t ht
    change H (s, t) ≤ m - 2 * δ * s
    linarith
  · have hcont : Continuous fun u : ℝ => H (u, t) :=
      hH.comp (continuous_id.prodMk continuous_const)
    have hdiff : DifferentiableOn ℝ (fun u : ℝ => H (u, t)) (interior (Set.Icc 0 s)) :=
      fun u _ => (hderiv u t).differentiableAt.differentiableWithinAt
    have hle : ∀ u ∈ interior (Set.Icc 0 s), deriv (fun z : ℝ => H (z, t)) u ≤ -(2 * δ) := by
      intro u hu
      rw [(hderiv u t).deriv]
      exact hDbound t ht u (interior_subset hu)
    have hv := (convex_Icc (0 : ℝ) s).image_sub_le_mul_sub_of_deriv_le
      hcont.continuousOn hdiff hle 0 ⟨le_refl 0, hs.le⟩ s ⟨hs.le, le_refl s⟩ hs.le
    have h0 : H (0, t) = f (γ t) := by simp only [H, zero_smul, add_zero]
    rw [h0, sub_zero] at hv
    change H (s, t) ≤ m - 2 * δ * s
    have hm := hmax t
    linarith

private theorem small_derivative_at_path_max
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 1 f) {a b : F} (γ : Path a b)
    (ha : f a ≤ 0) (hb : f b ≤ 0) {δ : ℝ} (hδ : 0 < δ)
    (hm : 0 < ⨆ t : I, f (γ t))
    (hvar : ∀ η : Path a b, η ≠ γ →
      (⨆ t : I, f (γ t)) < (⨆ t : I, f (η t)) +
        δ * dist γ.toContinuousMap η.toContinuousMap) :
    ∃ t : I, f (γ t) = (⨆ t : I, f (γ t)) ∧ ‖fderiv ℝ f (γ t)‖ ≤ 4 * δ := by
  classical
  let m : ℝ := ⨆ t : I, f (γ t)
  have hmax : ∀ t, f (γ t) ≤ m :=
    le_ciSup (isCompact_range (hf.continuous.comp γ.continuous)).bddAbove
  by_contra hn
  have hgrad : ∀ t : I, f (γ t) = m → 4 * δ < ‖fderiv ℝ f (γ t)‖ := by
    intro t ht
    exact lt_of_not_ge (fun hd => hn ⟨t, ht, hd⟩)
  obtain ⟨V, hV0, hV1, hVnorm, hVdesc⟩ :=
    continuous_descent_direction hf γ hm ha hb hgrad
  obtain ⟨s, hs, hdec⟩ := uniform_descent hf γ V hδ hmax hVdesc
  let η : Path a b :=
    ⟨⟨fun t => γ t + s • V t, γ.continuous.add (continuous_const.smul V.continuous)⟩,
      by simp only [hV0, smul_zero, add_zero, γ.source],
      by simp only [hV1, smul_zero, add_zero, γ.target]⟩
  have hη : (⨆ t : I, f (η t)) ≤ m - 2 * δ * s := ciSup_le hdec
  have hne : η ≠ γ := by
    intro h
    have hlt : (⨆ t : I, f (η t)) < m :=
      hη.trans_lt (sub_lt_self m (by positivity))
    rw [h] at hlt
    exact (lt_irrefl m) hlt
  have hdist : dist γ.toContinuousMap η.toContinuousMap ≤ s := by
    apply (ContinuousMap.dist_le hs.le).mpr
    intro t
    have heq : γ t - η t = -(s • V t) := by
      change γ t - (γ t + s • V t) = -(s • V t)
      abel
    rw [dist_eq_norm]
    change ‖γ t - η t‖ ≤ s
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hVnorm t) hs.le).trans_eq (mul_one s)
  have hv := hvar η hne
  have hmul := mul_le_mul_of_nonneg_left hdist hδ.le
  have hpos : 0 < δ * s := mul_pos hδ hs
  change m < (⨆ t : I, f (η t)) + δ * dist γ.toContinuousMap η.toContinuousMap at hv
  linarith

private theorem critical_point_of_sequence
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 1 f) (hps : PalaisSmale f)
    {c : ℝ} {u : ℕ → F}
    (hv : Filter.Tendsto (fun k => f (u k)) Filter.atTop (nhds c))
    (hd : Filter.Tendsto (fun k => fderiv ℝ f (u k)) Filter.atTop (nhds 0)) :
    ∃ x : F, IsCriticalPoint f x ∧ f x = c := by
  obtain ⟨M, hM⟩ := hv.norm.bddAbove_range
  have hb : ∃ M : ℝ, ∀ k, |f (u k)| ≤ M :=
    ⟨M, fun k => by simpa only [Real.norm_eq_abs] using hM (Set.mem_range_self k)⟩
  obtain ⟨x, φ, hφ, hx⟩ := hps u hb hd
  have hdx : Filter.Tendsto (fun k => fderiv ℝ f (u (φ k))) Filter.atTop
      (nhds (fderiv ℝ f x)) :=
    ((hf.continuous_fderiv (by norm_num)).tendsto x).comp hx
  have hvx : Filter.Tendsto (fun k => f (u (φ k))) Filter.atTop (nhds (f x)) :=
    (hf.continuous.tendsto x).comp hx
  exact ⟨x, tendsto_nhds_unique hdx (hd.comp hφ.tendsto_atTop),
    tendsto_nhds_unique hvx (hv.comp hφ.tendsto_atTop)⟩

/- **Mountain Pass Theorem** (Ambrosetti–Rabinowitz 1973). A `C¹`
functional on a real Banach space satisfying Palais–Smale with mountain
range geometry has a critical point at the mini-max level
`c ≥ ε > 0`. -/
/-- **Mountain pass theorem.** Let $E$ be a real Banach space and let $f : E \to \mathbb{R}$ be
continuously differentiable and satisfy the Palais–Smale condition. Let $a, b \in E$ and let
$\varepsilon, r$ be real numbers such that $a$ and $b$ are separated by a mountain range of $f$
at height $\varepsilon$ and radius $r$: $f(a) = 0$, $\varepsilon > 0$, $r > 0$,
$f(y) \ge \varepsilon$ for every $y$ with $\|y - a\| = r$, $\|b - a\| > r$ and $f(b) \le 0$.
Then the mountain pass level $c$ of $f$ between $a$ and $b$ satisfies $c \ge \varepsilon$, and
$f$ has a critical point $x$ with $f(x) = c$.

Source: A. Ambrosetti and P.H. Rabinowitz, 'Dual variational methods in critical point theory and
applications', J. Funct. Anal. 14 (1973) 349–381. Listed as §119 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `mountain_pass`. -/
public theorem mountain_pass [CompleteSpace E] (f : E → ℝ) (_hf : ContDiff ℝ 1 f)
    (_hps : PalaisSmale f) {a b : E} {ε r : ℝ} (_hmr : MountainRange f a b ε r) :
    ∃ x : E, IsCriticalPoint f x ∧
      f x = mountainPassLevel f a b ∧ ε ≤ mountainPassLevel f a b := by
  classical
  have hlower : ε ≤ mountainPassLevel f a b := mountain_pass_lower_bound _hf.continuous _hmr
  have happrox : ∀ δ : ℝ, 0 < δ → ∃ x : E,
      mountainPassLevel f a b ≤ f x ∧ f x ≤ mountainPassLevel f a b + δ ∧
        ‖fderiv ℝ f x‖ ≤ 4 * δ := by
    intro δ hδ
    obtain ⟨γ, hγ, hvar⟩ := almost_minimal_path _hf.continuous _hmr hδ
    have hm : 0 < ⨆ t : I, f (γ t) :=
      _hmr.2.1.trans_le (path_max_lower_bound _hf.continuous _hmr γ)
    obtain ⟨t, ht, hd⟩ := small_derivative_at_path_max _hf γ
      (by rw [_hmr.1]) _hmr.2.2.2.2.2 hδ hm hvar
    have hb : BddBelow (Set.range fun η : Path a b => ⨆ t : I, f (η t)) :=
      ⟨ε, by rintro _ ⟨η, rfl⟩; exact path_max_lower_bound _hf.continuous _hmr η⟩
    exact ⟨γ t, ht.symm ▸ ciInf_le hb γ, ht.symm ▸ hγ, hd⟩
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose u hu using fun n : ℕ => happrox (1 / (n + 1)) (hδ n)
  have hv : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (mountainPassLevel f a b)) :=
    Filter.Tendsto.squeeze tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n => (hu n).1) (fun n => (hu n).2.1)
  have hd : Filter.Tendsto (fun n => fderiv ℝ f (u n)) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (hu n).2.2)
      (by simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
  obtain ⟨x, hx, hfx⟩ := critical_point_of_sequence _hf _hps hv hd
  exact ⟨x, hx, hfx, hlower⟩

end MountainPassProblem
end Analysis

end MathlibExt.Analysis.MountainPassWanted
