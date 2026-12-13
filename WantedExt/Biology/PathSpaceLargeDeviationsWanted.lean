/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteSanov
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.PathSpaceLargeDeviationsWanted

open MeasureTheory ProbabilityTheory Filter Topology Convexity
open MathlibExt.InformationTheory.MethodOfTypes
open scoped BigOperators ContDiff

def histograms (g : ℕ) : Set (Fin g → ℝ) :=
  Set.range (fun p : StdSimplex ℝ (Fin g) => (p.weights : Fin g → ℝ))

def interiorHistogram {g : ℕ} (H : Fin g → ℝ) : Prop :=
  H ∈ histograms g ∧ ∀ j, 0 < H j

def interiorPath {g L : ℕ} (h : Fin (L + 1) → Fin g → ℝ) : Prop :=
  ∀ t, interiorHistogram (h t)

noncomputable def growthTotal {g : ℕ} (F H : Fin g → ℝ) : ℝ := ∑ j, F j * H j

noncomputable def growth {g : ℕ} (F H : Fin g → ℝ) : Fin g → ℝ :=
  fun j => F j * H j / growthTotal F H

def feasibleMutations {g : ℕ} (F H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) : Prop :=
  (∀ j k, 0 ≤ r j k) ∧ (∀ j, r j j = 0) ∧ ∀ j, ∑ k, r j k ≤ F j * H j

noncomputable def afterMutation {g : ℕ} (F H : Fin g → ℝ)
    (r : Fin g → Fin g → ℝ) : Fin g → ℝ :=
  fun j => (F j * H j - ∑ k, r j k + ∑ k, r k j) / growthTotal F H

noncomputable def mutationMass {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) (R : Fin g → Fin g → ℕ) : ℝ := by
  classical
  exact if feasibleMutations F H (fun j k => (R j k : ℝ) / N) then
    ∏ j, ∏ k, (poissonMeasure (Real.toNNReal (m * N * F j * H j * q j k))).real {R j k}
  else 0

noncomputable def sampleStepProb {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) (x : Fin N → Fin g) : ℝ :=
  ∑' R : Fin g → Fin g → ℕ,
    (mutationMass F q m N H R / ∑' S, mutationMass F q m N H S) *
      iidProb (afterMutation F H (fun j k => (R j k : ℝ) / N)) {x}

noncomputable def conditionalMean {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) : Fin g → ℝ :=
  fun j => ∑ x : Fin N → Fin g, sampleStepProb F q m N H x * empirical (seqType x) j

noncomputable def meanMap {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) : Fin g → ℝ :=
  afterMutation F H (fun j k => m * F j * H j * q j k)

noncomputable def meanPath {g L : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) : Fin (L + 1) → Fin g → ℝ :=
  fun t => (meanMap F q m)^[t.val] H

noncomputable def samplePath {g L N : ℕ} (H : Fin g → ℝ)
    (x : Fin L → Fin N → Fin g) : Fin (L + 1) → Fin g → ℝ :=
  Fin.cons H (fun t => empirical (seqType (x t)))

noncomputable def pathProb {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) (L N : ℕ) (A : Set (Fin (L + 1) → Fin g → ℝ)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => samplePath H x ∈ A),
    ∏ t : Fin L, sampleStepProb F q m N (samplePath H x t.castSucc) (x t)

noncomputable def histogramMeasure {g : ℕ} (H : Fin g → ℝ) : Measure (Fin g) :=
  ∑ j, ENNReal.ofReal (H j) • Measure.dirac j

noncomputable def selectionCost {g : ℕ} (G J : Fin g → ℝ) : ℝ :=
  (InformationTheory.klDiv (histogramMeasure G) (histogramMeasure J)).toReal

noncomputable def mutationCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, (m * F j * H j * q j k) *
    InformationTheory.klFun (r j k / (m * F j * H j * q j k))

noncomputable def oneStepCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H G : Fin g → ℝ) : ℝ := by
  classical
  exact if m = 0 then selectionCost G (growth F H) else
    sInf {c | ∃ r : Fin g → Fin g → ℝ, feasibleMutations F H r ∧
      (∀ j k, q j k = 0 → r j k = 0) ∧ (∀ j, 0 < afterMutation F H r j) ∧
      c = mutationCost F q m H r + selectionCost G (afterMutation F H r)}

noncomputable def firstOrderCorrection {g : ℕ} (F H G : Fin g → ℝ)
    (q : Fin g → Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, F j * H j * q j k *
    (1 - Real.exp (G k / (F k * H k)) / Real.exp (G j / (F j * H j)))

noncomputable def pathAction {g L : ℕ} (C : (Fin g → ℝ) → (Fin g → ℝ) → ℝ)
    (h : Fin (L + 1) → Fin g → ℝ) : ℝ :=
  ∑ t : Fin L, C (h t.castSucc) (h t.succ)

noncomputable def setAction {g L : ℕ} (C : (Fin g → ℝ) → (Fin g → ℝ) → ℝ)
    (A : Set (Fin (L + 1) → Fin g → ℝ)) : ℝ := sInf (pathAction C '' A)

def tube {g L : ℕ} (h : Fin (L + 1) → Fin g → ℝ) (ε : ℝ) :
    Set (Fin (L + 1) → Fin g → ℝ) :=
  {p | p 0 = h 0 ∧ (∀ t, p t ∈ histograms g) ∧ ∀ t j, |p t j - h t j| ≤ ε}

def endpointPaths {g L : ℕ} (H G : Fin g → ℝ) :
    Set (Fin (L + 1) → Fin g → ℝ) :=
  {h | interiorPath h ∧ h 0 = H ∧ h (Fin.last L) = G}

noncomputable def scaledLog (N : ℕ) (p : ℝ) : EReal :=
  ((N : ℝ) : EReal)⁻¹ * ENNReal.log (ENNReal.ofReal p)

def mostLikely {g L : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (sizes : ℕ → ℕ) (h : Fin (L + 1) → Fin g → ℝ) : Prop :=
  ∀ p ∈ endpointPaths (h 0) (h (Fin.last L)), ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop,
      Real.exp (-(sizes n : ℝ) * η) * pathProb F q m (h 0) L (sizes n)
        (tube p (1 / sizes n)) ≤ pathProb F q m (h 0) L (sizes n) (tube h (1 / sizes n))

/-- Path-space large deviations for daily growth–mutation–selection chains.
Assume g ≥ 2 genotypes with growth factors F j > 1, strictly increasing in j, and a mutation matrix
q with nonnegative entries, zero diagonal and rows summing to 1. Mutation counts are independent
Poisson counts conditioned on available cells, and selection is an independent sample of size `N`.
The one-step cost is the infimum of Poisson mutation cost plus Kullback–Leibler selection cost. For
every mutation rate 0 < m ≤ 10⁻⁶ and interior histograms H and G, it is nonnegative and vanishes
precisely when G is `meanMap` at H, which for interior H is the limit of the finite-population
conditional means. On histograms with every coordinate greater than a fixed `a > 0`, the cost is
smooth for sufficiently small mutation rates; its first-order expansion has an `O(m²)` remainder as
`m → 0+` for each fixed pair of interior histograms.

For 0 < m ≤ 10⁻⁶, `L + 1` observations and an interior centre path, paths start at the same
histogram and tubes are closed in the coordinate sup-distance. Population sizes tend to infinity
through positive integers N for which the initial histogram is the empirical histogram of a sample
of size N (N times it is an integer vector). Fixed interior tubes have normalized log probability
tending to minus their infimum action; radius `1/N` tubes have limit minus the center's action. The
mean trajectory is the unique zero-cost path. Most likely means maximal probability at exponential
scale, equivalently minimum action among interior paths with the same endpoints; this does not
assert a finite-`N` maximizer.

Sources: Yingxue Su, Brett Geiger, Ilya Timofeyev, Andreas Mang and Robert Azencott,
"Rare events analysis and computation for stochastic evolution of bacterial populations",
Stochastic Analysis and Applications 43 (2025), 1–29,
https://doi.org/10.1080/07362994.2024.2422913;
https://arxiv.org/abs/2308.14135v1, Sections 2–3, Theorem 3.1 and Sections 4–5.
The conditioning and uniform interior smoothness conventions are also explicit in
Azencott, Geiger and Timofeyev, "Large-deviation analysis for stochastic models of
bacterial evolution", https://arxiv.org/abs/1811.10176, Section 2.4.3 and Theorem 3.24. -/
public theorem_wanted daily_growth_mutation_selection_path_ldp
    (g : ℕ) (hg : 2 ≤ g) (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (hF : ∀ j, 1 < F j) (hOrder : StrictMono F)
    (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1) (hDiag : ∀ j, q j j = 0) :
    (∀ m : ℝ, 0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) →
      ∀ H G : Fin g → ℝ, interiorHistogram H → interiorHistogram G →
        0 ≤ oneStepCost F q m H G ∧
        (oneStepCost F q m H G = 0 ↔ G = meanMap F q m H)) ∧
    (∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        oneStepCost F q z.1 z.2.1 z.2.2)
        {z | 0 ≤ z.1 ∧ z.1 < δ ∧ interiorHistogram z.2.1 ∧ interiorHistogram z.2.2 ∧
          (∀ j, a < z.2.1 j) ∧ ∀ j, a < z.2.2 j}) ∧
    (∀ H G : Fin g → ℝ, interiorHistogram H → interiorHistogram G →
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun m => oneStepCost F q m H G - selectionCost G (growth F H) -
          m * firstOrderCorrection F H G q) (fun m : ℝ => m ^ 2)) ∧
    (∀ m : ℝ, 0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) →
      ∀ H : Fin g → ℝ, interiorHistogram H →
        Tendsto (fun N : ℕ => conditionalMean F q m N H) atTop (𝓝 (meanMap F q m H))) ∧
    (∀ (m : ℝ) (L : ℕ) (h : Fin (L + 1) → Fin g → ℝ) (sizes : ℕ → ℕ),
      0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) → interiorPath h →
      (∀ n, 0 < sizes n) → Tendsto sizes atTop atTop →
      (∀ n, ∃ x : Fin (sizes n) → Fin g, empirical (seqType x) = h 0) →
        (∀ ε : ℝ, 0 < ε → (∀ p ∈ tube h ε, interiorPath p) →
          Tendsto (fun n => scaledLog (sizes n) (pathProb F q m (h 0) L (sizes n) (tube h ε)))
            atTop (𝓝 ((-setAction (oneStepCost F q m) (tube h ε) : ℝ) : EReal))) ∧
        Tendsto (fun n => scaledLog (sizes n)
          (pathProb F q m (h 0) L (sizes n) (tube h (1 / sizes n))))
          atTop (𝓝 ((-pathAction (oneStepCost F q m) h : ℝ) : EReal)) ∧
        interiorPath (meanPath F q m (h 0) : Fin (L + 1) → Fin g → ℝ) ∧
        pathAction (oneStepCost F q m) (meanPath F q m (h 0) : Fin (L + 1) → Fin g → ℝ) = 0 ∧
        (pathAction (oneStepCost F q m) h = 0 ↔ h = meanPath F q m (h 0)) ∧
        (mostLikely F q m sizes h ↔
          IsMinOn (pathAction (oneStepCost F q m)) (endpointPaths (h 0) (h (Fin.last L))) h))

end WantedExt.Biology.PathSpaceLargeDeviationsWanted
