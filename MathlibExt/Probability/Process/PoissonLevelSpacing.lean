/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import MathlibExt.Probability.Process.PoissonProcessInterarrival
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.TietzeExtension
import MathlibExt.Probability.Process.PoissonPointProcess

/-!
# Poisson level spacing for decoupled diagonal matrices

The eigenvalues of a diagonal matrix `diag(X_1, …, X_N)` are its entries. When the entries are
independent with a common law of density `ρ`, centring them at an energy `E` where `ρ` is
continuous and positive and scaling them by `N ρ(E)` gives point processes that converge in
distribution, for the vague topology, to a homogeneous Poisson point process of intensity `1` on
`ℝ`. The gaps between the consecutive points of such a process to the right of a reference point
are independent with the exponential law of rate `1`, whose density `e^{-s}` is largest at `0`:
in this `β = 0` model the levels do not repel each other.

## Main definitions

* `IsLocallyFiniteCounting μ`: the measure `μ` on `ℝ` is a locally finite counting measure.
* `vagueTopology`: the vague topology on measures on `ℝ`, induced by the integrals of the
  compactly supported continuous functions.
* `ConvergesInDistributionVague`: the expectations of every bounded functional that is vaguely
  continuous on the locally finite counting measures converge.
* `IsUnitPoissonProcess`: a homogeneous Poisson point process on `ℝ` of intensity `1`.
* `unfoldedProcess`: the unfolded eigenvalue point process `∑_{k=1}^N δ_{N ρ(E)(X_k - E)}`.
* `countFrom η a`: the counting process `t ↦ η((a, a + t])` of the points to the right of `a`.

## Main results

* `convergesInDistributionVague_unfoldedProcess`: for independent entries with the common law of
  density `ρ`, where `ρ` is continuous and positive at `E`, the unfolded processes converge, in
  this sense, to every homogeneous Poisson point process of intensity `1`.
* `decoupledDiagonal_poissonLevelSpacing`: such a process exists, the unfolded processes converge
  to it, its gaps to the right of any reference point are i.i.d. exponential of rate `1`, and the
  density `e^{-s}` has total mass `1`, mean `1` and value `1` at `0`.

## Implementation notes

* Existence: as in the proof of the existence theorem of Last and Penrose (Theorem 3.6), the
  process is a superposition of independent Poisson point processes of finite intensity, here
  Lebesgue measure on the unit cells `[z, z + 1)`, `z : ℤ`: a Poisson number of mean `1` of
  independent uniform points in each cell
  (`MathlibExt.Probability.PoissonPointProcess.poissonPointProcess`). The counts of pairwise
  disjoint bounded sets then have independent Poisson laws, by a computation of characteristic
  functions.
* Convergence: the counts in the cells of mesh `1 / n` that cover `[-n, n)` determine a locally
  finite counting measure up to an error that vanishes vaguely as `n → ∞`. As the functional is
  only continuous, the error is controlled by its oscillation over the measures with the same
  counts, which tends to `0` at every locally finite counting measure. For fixed `n`, the counts
  of the unfolded process are a sum of `N` independent indicator vectors, and Lévy's continuity
  theorem makes their laws converge to those of the counts of the limit: a form, for several
  cells at once, of the Poisson limit theorem of Last and Penrose (Proposition 1.4). A Tietze
  extension from the lattice of count vectors passes this to every bounded function of the counts.
* Spacings: `countFrom η a`, which counts the points to the right of `a` from `a` on, is a Poisson
  process of rate `1` in the sense of `IsPoissonProcess`. Its interarrival times are then i.i.d.
  exponential of rate `1` by `IsPoissonProcess.iIndepFun_interarrival` and
  `IsPoissonProcess.hasLaw_interarrival`, one direction of the interval theorem of Last and
  Penrose (Theorem 7.2).

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process* (Proposition 1.4, Theorems 3.6 and
  7.2)][last2017poisson]
-/

@[expose] public section

namespace WantedExt.Probability.PoissonLevelSpacingWanted

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Filter Topology
open scoped ENNReal NNReal CompactlySupported

/-- **Locally finite counting measure.** A measure `μ` on `ℝ` is a locally finite counting
measure if its restriction to every bounded interval `[-T, T]` is a finite sum of Dirac masses,
counted with multiplicity.

Source: introduced here, for the locally finite counting measures on `ℝ` of G. Last and
M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University Press (2017),
Chapter 2 and Definition 2.11. -/
def IsLocallyFiniteCounting (μ : Measure ℝ) : Prop :=
  ∀ T : ℝ, ∃ a : Multiset ℝ, μ.restrict (Set.Icc (-T) T) = (a.map Measure.dirac).sum

/-- **Vague topology.** The topology on measures on `ℝ` induced by the maps `μ ↦ ∫ f dμ` for the
compactly supported continuous functions `f : ℝ → ℝ`: a net of measures converges vaguely when
all these integrals converge.

Source: introduced here, for the vague topology on locally finite counting measures on `ℝ` in
which the page states its convergence; the page cites M. L. Mehta, *Random Matrices*, 3rd ed.,
Academic Press (2004), Chapter 16, and P. J. Forrester, *Log-Gases and Random Matrices*, Princeton
University Press (2010), Chapter 8, whose locators are not checked here. -/
@[instance_reducible]
noncomputable def vagueTopology : TopologicalSpace (Measure ℝ) :=
  TopologicalSpace.induced (fun μ (f : ℝ →C_c ℝ) => ∫ x, f x ∂μ) inferInstance

/-- **Convergence in distribution for the vague topology.** This tests convergence of integrals
against every bounded real function on measures whose restriction to locally finite counting
measures is vaguely continuous. For random locally finite counting measures on probability spaces,
this is the bounded-continuous-test criterion for weak convergence of their laws.

Source: introduced here, for the weak convergence of point processes that the page states; the
page cites M. L. Mehta, *Random Matrices*, 3rd ed., Academic Press (2004), Chapter 16, and
P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), Chapter 8,
whose locators are not checked here. -/
def ConvergesInDistributionVague {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (ξ : ℕ → Ω → Measure ℝ) (P' : Measure Ω') (η : Ω' → Measure ℝ) : Prop :=
  ∀ F : Measure ℝ → ℝ, (∃ C : ℝ, ∀ μ, |F μ| ≤ C) →
    @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ} →
      Tendsto (fun N => ∫ ω, F (ξ N ω) ∂P) atTop (𝓝 (∫ ω', F (η ω') ∂P'))

/-- **Homogeneous Poisson point process of intensity `1`.** A random measure `η` on `ℝ`, defined
on a probability space `(Ω', P')`, is a homogeneous Poisson point process of intensity `1` when
almost every `η ω` is a locally finite counting measure, the count `η(A)` of every bounded
measurable set `A` has the Poisson law of mean `|A|`, its Lebesgue measure, and the counts of
pairwise disjoint bounded measurable sets are independent.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge
University Press (2017), Definition 3.1 (Poisson processes) and Section 7.1 (homogeneous Poisson
processes, of intensity measure a multiple of Lebesgue measure), for the intensity measure Lebesgue
measure on `ℝ`; the counts are required on the bounded sets, the others being determined by them. -/
def IsUnitPoissonProcess {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (η : Ω' → Measure ℝ) : Prop :=
  IsProbabilityMeasure P' ∧ AEMeasurable η P' ∧
    (∀ᵐ ω ∂P', IsLocallyFiniteCounting (η ω)) ∧
    (∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
      HasLaw (fun ω => η ω A)
        ((poissonMeasure (volume A).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) P') ∧
    (∀ (m : ℕ) (A : Fin m → Set ℝ), (∀ j, MeasurableSet (A j) ∧ Bornology.IsBounded (A j)) →
      Pairwise (fun j k => Disjoint (A j) (A k)) → iIndepFun (fun j ω => η ω (A j)) P')

/-- **Locally unfolded eigenvalue point process.** For a function `ρ`, an energy `E`, random
variables `X 1, X 2, …` and `N : ℕ`, the random counting measure
`Ξ_N^{(E)} = ∑_{k=1}^N δ_{N ρ(E) (X_k - E)}`: the eigenvalues `X_1, …, X_N` of the decoupled
diagonal matrix `diag(X_1, …, X_N)`, centred at `E` and scaled by `N ρ(E)`.

Source: M. L. Mehta, *Random Matrices*, 3rd ed., Academic Press (2004), Section 1.5 and
Chapter 16; P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
Section 1.3 and Chapter 8. These locators are the page's own and are not checked here. -/
noncomputable def unfoldedProcess {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) : Measure ℝ :=
  ∑ k ∈ Finset.Icc 1 N, Measure.dirac ((N : ℝ) * ρ E * (X k ω - E))

/-- **Counting process to the right of a reference point.** For random measures `η` on `ℝ` and a
real `a`, the counting process `t ↦ η((a, a + t])`, `t ≥ 0`, read as a natural number (`0` where the
count is infinite). For a locally finite counting measure, if a kth point exists strictly to the
right of `a` (`k ≥ 1`, counting multiplicity), its distance from `a` is the kth hitting time. If the
next point also exists, `interarrival k` is the gap between them.

Source: introduced here, for the arrival times `T_n` of a point process on the half-line of
G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University
Press (2017), Section 7.1, applied to the points to the right of `a`. -/
noncomputable def countFrom {Ω' : Type*} (η : Ω' → Measure ℝ) (a : ℝ) : ℝ≥0 → Ω' → ℕ :=
  fun t ω => ⌊(η ω (Set.Ioc a (a + t))).toReal⌋₊

/-! ### The exponential gap density -/

private lemma gammaPDFReal_one_one {s : ℝ} (hs : 0 ≤ s) : gammaPDFReal 1 1 s = Real.exp (-s) := by
  simp [gammaPDFReal, hs]

private lemma setIntegral_gammaPDFReal_one_one {g : ℝ → ℝ} :
    (∫ s in Set.Ici (0 : ℝ), g s * gammaPDFReal 1 1 s) =
      ∫ s in Set.Ioi (0 : ℝ), g s * Real.exp (-s) := by
  rw [integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [gammaPDFReal_one_one (le_of_lt hs)]

private lemma gamma_facts :
    (∀ s : ℝ, 0 ≤ s → gammaPDFReal 1 1 s = Real.exp (-s)) ∧
    (∫ s in Set.Ici (0 : ℝ), gammaPDFReal 1 1 s) = 1 ∧
    (∫ s in Set.Ici (0 : ℝ), s * gammaPDFReal 1 1 s) = 1 ∧
    gammaPDFReal 1 1 0 = 1 ∧ 0 < gammaPDFReal 1 1 0 := by
  have h0 : gammaPDFReal 1 1 0 = 1 := by simp [gammaPDFReal_one_one le_rfl]
  refine ⟨fun s hs => gammaPDFReal_one_one hs, ?_, ?_, h0, by rw [h0]; exact one_pos⟩
  · have := setIntegral_gammaPDFReal_one_one (g := fun _ => 1)
    simp only [one_mul] at this
    rw [this, integral_exp_neg_Ioi_zero]
  · have hΓ : Real.Gamma 2 = 1 := by simp
    rw [setIntegral_gammaPDFReal_one_one, ← hΓ, Real.Gamma_eq_integral two_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    norm_num [mul_comm]

/-! ### The counting process to the right of a reference point -/

/-- A finite sum of Dirac masses gives a measurable set the number of its points in the set. -/
private lemma multiset_sum_dirac_apply (a : Multiset ℝ) {s : Set ℝ} [DecidablePred (· ∈ s)] :
    (a.map Measure.dirac).sum s = ((a.filter (· ∈ s)).card : ℝ≥0∞) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, ih, Measure.dirac_apply]
    by_cases hx : x ∈ s
    · simp [hx, Multiset.filter_cons_of_pos, add_comm]
    · simp [hx, Multiset.filter_cons_of_neg]

private lemma exists_subset_Icc_of_isBounded {B : Set ℝ} (hb : Bornology.IsBounded B) :
    ∃ T : ℝ, B ⊆ Set.Icc (-T) T := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hb
  exact ⟨r, by simpa [Real.closedBall_eq_Icc] using hr⟩

/-- A locally finite counting measure gives a bounded measurable set a natural number of points. -/
private lemma IsLocallyFiniteCounting.exists_nat {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ)
    {B : Set ℝ} (hb : Bornology.IsBounded B) : ∃ k : ℕ, μ B = k := by
  classical
  obtain ⟨T, hT⟩ := exists_subset_Icc_of_isBounded hb
  obtain ⟨a, ha⟩ := hμ T
  have h : μ B = μ.restrict (Set.Icc (-T) T) B := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.2 hT]
  rw [h, ha, multiset_sum_dirac_apply a]
  exact ⟨_, rfl⟩

private lemma floor_toReal_natCast (k : ℕ) : ⌊(k : ℝ≥0∞).toReal⌋₊ = k := by simp

private lemma countFrom_sub {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ) (a : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ⌊(μ (Set.Ioc a (a + t))).toReal⌋₊ - ⌊(μ (Set.Ioc a (a + s))).toReal⌋₊ =
      ⌊(μ (Set.Ioc (a + s) (a + t))).toReal⌋₊ := by
  have hsplit : Set.Ioc a (a + t) = Set.Ioc a (a + s) ∪ Set.Ioc (a + (s : ℝ)) (a + t) :=
    (Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right s.coe_nonneg)
      (add_le_add_right (NNReal.coe_le_coe.2 hst) a)).symm
  obtain ⟨k₁, hk₁⟩ := hμ.exists_nat (Metric.isBounded_Ioc a (a + s))
  obtain ⟨k₂, hk₂⟩ := hμ.exists_nat (Metric.isBounded_Ioc (a + (s : ℝ)) (a + t))
  rw [hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hk₁, hk₂,
    ← Nat.cast_add, floor_toReal_natCast, floor_toReal_natCast, floor_toReal_natCast,
    Nat.add_sub_cancel_left]

private lemma hasLaw_floor_count {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {η : Ω' → Measure ℝ} (hη : IsUnitPoissonProcess P' η) {A : Set ℝ} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) :
    HasLaw (fun ω => ⌊(η ω A).toReal⌋₊) (poissonMeasure (volume A).toNNReal) P' := by
  have hg : Measurable (fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) := ENNReal.measurable_toReal.nat_floor
  have h1 : HasLaw (fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) (poissonMeasure (volume A).toNNReal)
      ((poissonMeasure (volume A).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg measurable_from_nat]
    have : ((fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) ∘ fun n : ℕ => (n : ℝ≥0∞)) = id := by
      funext n
      simp
    rw [this, Measure.map_id]
  exact h1.comp (hη.2.2.2.1 A hA hb)

private lemma isPoissonProcess_countFrom {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {η : Ω' → Measure ℝ} (hη : IsUnitPoissonProcess P' η) (a : ℝ) :
    IsPoissonProcess (countFrom η a) 1 P' := by
  have hLF := hη.2.2.1
  have hg : Measurable (fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) := ENNReal.measurable_toReal.nat_floor
  refine ⟨Eventually.of_forall fun ω => by simp [countFrom], ?_, ?_, ?_⟩
  · filter_upwards [hLF] with ω hω
    intro s t hst
    obtain ⟨k, hk⟩ := hω.exists_nat (Metric.isBounded_Ioc a (a + t))
    refine Nat.floor_le_floor (ENNReal.toReal_mono (by simp [hk]) (measure_mono ?_))
    exact Set.Ioc_subset_Ioc_right (add_le_add_right (NNReal.coe_le_coe.2 hst) a)
  · intro n τ hτ
    let A : Fin n → Set ℝ := fun i => Set.Ioc (a + τ i.castSucc) (a + τ i.succ)
    have hAd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      have key : ∀ i j : Fin n, i < j → Disjoint (A i) (A j) := by
        intro i j hij
        have h : τ i.succ ≤ τ j.castSucc := hτ (Fin.succ_le_castSucc_iff.2 hij)
        exact Set.Ioc_disjoint_Ioc_of_le (add_le_add_right (NNReal.coe_le_coe.2 h) a)
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    have hind := (hη.2.2.2.2 n A (fun j => ⟨measurableSet_Ioc, Metric.isBounded_Ioc _ _⟩) hAd).comp
      (fun _ => fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) (fun _ => hg)
    refine iIndepFun.congr (fun i => ?_) hind
    filter_upwards [hLF] with ω hω
    exact (countFrom_sub hω a (hτ (Fin.castSucc_le_succ i))).symm
  · intro s t hst
    have h := hasLaw_floor_count hη (A := Set.Ioc (a + (s : ℝ)) (a + t)) measurableSet_Ioc
      (Metric.isBounded_Ioc _ _)
    have hvol : (volume (Set.Ioc (a + (s : ℝ)) (a + t))).toNNReal = 1 * (t - s) := by
      rw [Real.volume_Ioc, one_mul, add_sub_add_left_eq_sub]
      ext
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal
        (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), NNReal.coe_sub hst]
    rw [hvol] at h
    refine h.congr ?_
    filter_upwards [hLF] with ω hω
    exact countFrom_sub hω a hst

private lemma interarrival_part {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (η : Ω' → Measure ℝ) (hη : IsUnitPoissonProcess P' η) (a : ℝ) :
    iIndepFun (fun k ω => interarrival (countFrom η a) (k + 1) ω) P' ∧
      ∀ k, HasLaw (fun ω => interarrival (countFrom η a) (k + 1) ω) (expMeasure 1) P' := by
  have hN := isPoissonProcess_countFrom hη a
  exact ⟨(hN.iIndepFun_interarrival one_pos).precomp (add_left_injective 1),
    fun k => hN.hasLaw_interarrival one_pos (k + 1)⟩

/-! ### Finite sums of Dirac masses -/

/-- A measure on `ℝ` that is a finite sum of Dirac masses. -/
private def IsFinCounting (μ : Measure ℝ) : Prop :=
  ∃ a : Multiset ℝ, μ = (a.map Measure.dirac).sum

private lemma isFinCounting_zero : IsFinCounting 0 := ⟨0, by simp⟩

private lemma IsFinCounting.add {μ ν : Measure ℝ} (hμ : IsFinCounting μ) (hν : IsFinCounting ν) :
    IsFinCounting (μ + ν) := by
  obtain ⟨a, rfl⟩ := hμ
  obtain ⟨b, rfl⟩ := hν
  exact ⟨a + b, by simp [Multiset.map_add, Multiset.sum_add]⟩

private lemma isFinCounting_dirac (x : ℝ) : IsFinCounting (Measure.dirac x) := ⟨{x}, by simp⟩

private lemma isFinCounting_sum {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    (h : ∀ i ∈ s, IsFinCounting (f i)) : IsFinCounting (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsFinCounting (fun _ _ => IsFinCounting.add) isFinCounting_zero h

private lemma isFinCounting_restrict_dirac (x : ℝ) (s : Set ℝ) :
    IsFinCounting ((Measure.dirac x).restrict s) := by
  classical
  rw [restrict_dirac]
  split_ifs
  exacts [isFinCounting_dirac x, isFinCounting_zero]

private lemma restrict_multiset_sum_dirac (a : Multiset ℝ) (s : Set ℝ) [DecidablePred (· ∈ s)] :
    ((a.map Measure.dirac).sum).restrict s = ((a.filter (· ∈ s)).map Measure.dirac).sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Measure.restrict_add, ih, restrict_dirac]
    by_cases hx : x ∈ s
    · simp [hx, Multiset.filter_cons_of_pos]
    · simp [hx, Multiset.filter_cons_of_neg]

private lemma IsFinCounting.isLocallyFiniteCounting {μ : Measure ℝ} (hμ : IsFinCounting μ) :
    IsLocallyFiniteCounting μ := by
  classical
  obtain ⟨a, rfl⟩ := hμ
  intro T
  exact ⟨_, restrict_multiset_sum_dirac a (Set.Icc (-T) T)⟩

/-! ### Existence: independent Poisson points in the unit cells -/

section Existence

open MathlibExt.Probability.PoissonPointProcess

/-- Lebesgue measure on the unit cell `[z, z + 1)`. -/
private noncomputable def cellMeasure (z : ℤ) : Measure ℝ :=
  volume.restrict (Set.Ico (z : ℝ) (z + 1))

private instance instIsProbabilityMeasureCellMeasure (z : ℤ) :
    IsProbabilityMeasure (cellMeasure z) :=
  ⟨by simp [cellMeasure]⟩

/-- The randomness of one cell: a Poisson number of points of mean `1` and i.i.d. uniform
positions in the cell. -/
private noncomputable def cellLaw (z : ℤ) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => cellMeasure z)

private instance instIsProbabilityMeasureCellLaw (z : ℤ) : IsProbabilityMeasure (cellLaw z) := by
  unfold cellLaw
  infer_instance

/-- The point process of one cell: the first `x.1` of the points `x.2`. -/
private noncomputable def cellProcess (x : ℕ × (ℕ → ℝ)) : Measure ℝ :=
  ∑ i ∈ Finset.range x.1, Measure.dirac (x.2 i)

private lemma cellProcess_apply (x : ℕ × (ℕ → ℝ)) (s : Set ℝ) :
    cellProcess x s = ∑ i ∈ Finset.range x.1, s.indicator 1 (x.2 i) := by
  simp [cellProcess]

private lemma cellProcess_apply_ne_top (x : ℕ × (ℕ → ℝ)) (s : Set ℝ) :
    cellProcess x s ≠ ∞ := by
  rw [cellProcess_apply x s]
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  by_cases h : x.2 i ∈ s <;> simp [h]

private lemma measurable_cellProcess : Measurable cellProcess := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [cellProcess_apply _ s]
  have h : Measurable fun x : (ℕ → ℝ) × ℕ =>
      ∑ i ∈ Finset.range x.2, s.indicator (1 : ℝ → ℝ≥0∞) (x.1 i) := by
    refine measurable_from_prod_countable_left fun k => ?_
    dsimp only
    exact Finset.measurable_sum _ fun i _ =>
      ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_one).indicator hs).comp
        (measurable_pi_apply i)
  exact h.comp (measurable_snd.prodMk measurable_fst)

/-- The superposition of the cell processes. -/
private noncomputable def superposition (ω : ℤ → ℕ × (ℕ → ℝ)) : Measure ℝ :=
  Measure.sum fun z => cellProcess (ω z)

private lemma measurable_superposition : Measurable superposition := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [superposition, Measure.sum_apply _ hs]
  exact Measurable.tsum fun z =>
    (Measure.measurable_coe hs).comp (measurable_cellProcess.comp (measurable_pi_apply z))

/-- The law of the independent cell randomness. -/
private noncomputable def unitLaw : Measure (ℤ → ℕ × (ℕ → ℝ)) :=
  Measure.infinitePi cellLaw

/-- The configurations whose points all lie in their cells. -/
private def goodSet : Set (ℤ → ℕ × (ℕ → ℝ)) :=
  {ω | ∀ (z : ℤ) (i : ℕ), (ω z).2 i ∈ Set.Ico (z : ℝ) (z + 1)}

private lemma ae_goodSet : ∀ᵐ ω ∂unitLaw, ω ∈ goodSet := by
  simp only [goodSet, Set.mem_ofPred_eq]
  rw [ae_all_iff]
  intro z
  rw [ae_all_iff]
  intro i
  have hz : Measurable fun ω : ℤ → ℕ × (ℕ → ℝ) => ω z := measurable_pi_apply z
  have hlaw : unitLaw.map (fun ω => (ω z).2 i) = cellMeasure z := by
    have h1 : unitLaw.map (fun ω => ω z) = cellLaw z := Measure.infinitePi_map_eval _ z
    have h2 : (cellLaw z).map Prod.snd = Measure.infinitePi fun _ : ℕ => cellMeasure z := by
      rw [cellLaw, Measure.map_snd_prod]
      simp
    have h3 : (Measure.infinitePi fun _ : ℕ => cellMeasure z).map (fun U => U i) =
        cellMeasure z := Measure.infinitePi_map_eval _ i
    rw [show (fun ω : ℤ → ℕ × (ℕ → ℝ) => (ω z).2 i) =
        (fun U : ℕ → ℝ => U i) ∘ Prod.snd ∘ (fun ω => ω z) from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_snd.comp hz),
      ← Measure.map_map measurable_snd hz, h1, h2, h3]
  have h : ∀ᵐ x ∂cellMeasure z, x ∈ Set.Ico (z : ℝ) (z + 1) := ae_restrict_mem measurableSet_Ico
  rw [← hlaw] at h
  exact ae_of_ae_map ((measurable_pi_apply i).comp (measurable_snd.comp hz)).aemeasurable h

/-- The indices of the unit cells that can meet `[-T, T]`. -/
private noncomputable def cellsMeeting (T : ℝ) : Finset ℤ :=
  Finset.Icc (⌊-T⌋ - 1) ⌈T⌉

private lemma cellProcess_eq_zero {x : ℕ × (ℕ → ℝ)} {z : ℤ}
    (hx : ∀ i, x.2 i ∈ Set.Ico (z : ℝ) (z + 1)) {T : ℝ} (hz : z ∉ cellsMeeting T)
    {s : Set ℝ} (hsT : s ⊆ Set.Icc (-T) T) : cellProcess x s = 0 := by
  rw [cellProcess_apply x s]
  refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => hz ?_) _
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h3, h4⟩ := hsT hi
  simp only [cellsMeeting, Finset.mem_Icc]
  constructor
  · have : (⌊-T⌋ : ℝ) ≤ -T := Int.floor_le _
    have : ((⌊-T⌋ - 1 : ℤ) : ℝ) < z := by push_cast; linarith
    exact_mod_cast this.le
  · have : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil _
    have : (z : ℝ) ≤ ⌈T⌉ := by linarith
    exact_mod_cast this

private lemma superposition_apply {ω : ℤ → ℕ × (ℕ → ℝ)} (hω : ω ∈ goodSet) {T : ℝ} {s : Set ℝ}
    (hsT : s ⊆ Set.Icc (-T) T) :
    superposition ω s = ∑ z ∈ cellsMeeting T, cellProcess (ω z) s := by
  rw [superposition, Measure.sum_apply_of_countable]
  exact tsum_eq_sum fun z hz => cellProcess_eq_zero (hω z) hz hsT

private lemma isLocallyFiniteCounting_superposition {ω : ℤ → ℕ × (ℕ → ℝ)} (hω : ω ∈ goodSet) :
    IsLocallyFiniteCounting (superposition ω) := by
  intro T
  have key : (superposition ω).restrict (Set.Icc (-T) T) = ∑ z ∈ cellsMeeting T,
      ∑ i ∈ Finset.range (ω z).1, (Measure.dirac ((ω z).2 i)).restrict (Set.Icc (-T) T) := by
    ext s hs
    rw [Measure.restrict_apply hs,
      superposition_apply hω Set.inter_subset_right]
    simp [cellProcess, Measure.restrict_apply hs]
  obtain ⟨a, ha⟩ := isFinCounting_sum _ _ fun z _ => isFinCounting_sum _ _ fun i _ =>
    isFinCounting_restrict_dirac ((ω z).2 i) (Set.Icc (-T) T)
  exact ⟨a, key.trans ha⟩

/-! ### The law of one cell -/

private lemma map_restrictFin (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun U (i : Fin k) => U i) =
      Measure.pi fun _ : Fin k => μ := by
  classical
  have hm : Measurable fun (U : ℕ → ℝ) (i : Fin k) => U i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set ℝ := fun i => if h : i < k then s ⟨i, h⟩ else Set.univ
  have hset : (fun (U : ℕ → ℝ) (i : Fin k) => U i) ⁻¹' Set.univ.pi s =
      (↑(Finset.range k) : Set ℕ).pi t := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio, t]
    constructor
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩
    · intro h i
      simpa [i.2] using h i i.2
  have ht : ∀ i ∈ Finset.range k, MeasurableSet (t i) := by
    intro i _
    by_cases h : i < k
    · simpa [t, h] using hs ⟨i, h⟩
    · simp [t, h]
  rw [hset, Measure.infinitePi_pi _ ht, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t, i.2]

private lemma map_cellProcess (z : ℤ) :
    (cellLaw z).map cellProcess = poissonPointProcess (cellMeasure z) := by
  ext B hB
  have hpre := measurable_cellProcess hB
  rw [Measure.map_apply measurable_cellProcess hB, cellLaw, Measure.prod_apply hpre,
    lintegral_countable', poissonPointProcess, Measure.sum_apply _ hB]
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_countingMeasure k) hB,
    mul_comm]
  congr 1
  · rw [poissonMeasure_singleton]
    simp
  · have hset : Prod.mk k ⁻¹' (cellProcess ⁻¹' B) =
        (fun (U : ℕ → ℝ) (i : Fin k) => U i) ⁻¹' (countingMeasure ⁻¹' B) := by
      ext U
      simp only [Set.mem_preimage, cellProcess, countingMeasure]
      rw [Finset.sum_range]
    rw [hset, ← Measure.map_apply (μ := Measure.infinitePi fun _ : ℕ => cellMeasure z)
      (Measurable.of_eval fun (i : Fin k) => measurable_pi_apply (i : ℕ))
      ((measurable_countingMeasure (E := ℝ) k) hB), map_restrictFin]

private instance instIsProbabilityMeasureUnitLaw : IsProbabilityMeasure unitLaw := by
  unfold unitLaw
  infer_instance

private lemma measurable_toLp_fin (m : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
  (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable

private lemma charFun_cell {m : ℕ} (A : Fin m → Set ℝ) (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (z : ℤ) (t : EuclideanSpace ℝ (Fin m)) :
    charFun ((cellLaw z).map fun x => WithLp.toLp 2 fun j => (cellProcess x (A j)).toReal) t =
      ∏ j, Complex.exp (((cellMeasure z (A j)).toNNReal : ℝ) *
        (Complex.exp (t j * Complex.I) - 1)) := by
  have hc : Measurable fun ν : Measure ℝ => fun j => ν (A j) :=
    Measurable.of_eval fun j => Measure.measurable_coe (hA j)
  have hr : Measurable fun c : Fin m → ℝ≥0∞ => fun j => (c j).toReal :=
    Measurable.of_eval fun j => ENNReal.measurable_toReal.comp (measurable_pi_apply j)
  have hl := measurable_toLp_fin m
  have h1 : (cellLaw z).map (fun x => WithLp.toLp 2 fun j => (cellProcess x (A j)).toReal) =
      (Measure.pi fun j => (poissonMeasure (cellMeasure z (A j)).toNNReal).map
        (Nat.cast : ℕ → ℝ)).map (WithLp.toLp 2) := by
    have : (fun x : ℕ × (ℕ → ℝ) => WithLp.toLp 2 fun j => (cellProcess x (A j)).toReal) =
        (((WithLp.toLp 2) ∘ (fun c : Fin m → ℝ≥0∞ => fun j => (c j).toReal)) ∘
          (fun ν : Measure ℝ => fun j => ν (A j))) ∘ cellProcess := rfl
    rw [this, ← Measure.map_map ((hl.comp hr).comp hc) measurable_cellProcess, map_cellProcess,
      ← Measure.map_map (hl.comp hr) hc, map_apply_pi _ A hA hd, ← Measure.map_map hl hr,
      Measure.pi_map_pi (fun _ => ENNReal.measurable_toReal.aemeasurable)]
    congr 2
    funext j
    rw [Measure.map_map ENNReal.measurable_toReal measurable_from_nat]
    congr 1
  rw [h1, charFun_pi]
  simp [charFun_map_cast_poissonMeasure]

private lemma subset_iUnion_cells (T : ℝ) :
    Set.Icc (-T) T ⊆ ⋃ z ∈ cellsMeeting T, Set.Ico (z : ℝ) (z + 1) := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_Ico, cellsMeeting, Finset.mem_Icc]
  refine ⟨⌊x⌋, ⟨?_, ?_⟩, Int.floor_le x, Int.lt_floor_add_one x⟩
  · have : ⌊-T⌋ ≤ ⌊x⌋ := Int.floor_mono hx.1
    omega
  · have h1 : (⌊x⌋ : ℝ) ≤ T := (Int.floor_le x).trans hx.2
    have h2 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
    exact_mod_cast h1.trans h2

private lemma sum_cellMeasure {A : Set ℝ} (hA : MeasurableSet A) {T : ℝ} (hT : A ⊆ Set.Icc (-T) T) :
    ∑ z ∈ cellsMeeting T, (cellMeasure z A).toNNReal = (volume A).toNNReal := by
  have hfin : ∀ z ∈ cellsMeeting T, cellMeasure z A ≠ ∞ := fun z _ => measure_ne_top _ _
  rw [← ENNReal.toNNReal_sum hfin]
  congr 1
  simp only [cellMeasure, Measure.restrict_apply hA]
  rw [← measure_biUnion_finset]
  · congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_left, exists_prop]
    constructor
    · rintro ⟨hx, _⟩
      exact hx
    · intro hx
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (subset_iUnion_cells T (hT hx))
      exact ⟨hx, z, hz, hxz⟩
  · intro z _ z' _ hzz'
    exact ((Set.pairwise_disjoint_Ico_intCast (α := ℝ)) hzz').mono Set.inter_subset_right
      Set.inter_subset_right
  · exact fun z _ => hA.inter measurableSet_Ico

private lemma map_counts_superposition {m : ℕ} (A : Fin m → Set ℝ) (hA : ∀ j, MeasurableSet (A j))
    (hAb : ∀ j, Bornology.IsBounded (A j)) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    unitLaw.map (fun ω j => (superposition ω (A j)).toReal) =
      Measure.pi fun j => (poissonMeasure (volume (A j)).toNNReal).map (Nat.cast : ℕ → ℝ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ j, A j ⊆ Set.Icc (-T) T := by
    obtain ⟨T, hT⟩ := exists_subset_Icc_of_isBounded (Bornology.isBounded_iUnion.2 hAb)
    exact ⟨T, fun j => (Set.subset_iUnion A j).trans hT⟩
  let X : ℤ → ℕ × (ℕ → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun _ x => WithLp.toLp 2 fun j => (cellProcess x (A j)).toReal
  have hX : ∀ z, Measurable (X z) := fun z => (measurable_toLp_fin m).comp
    (Measurable.of_eval fun j => ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (hA j)).comp measurable_cellProcess))
  have hV : Measurable fun ω : ℤ → ℕ × (ℕ → ℝ) => fun j => (superposition ω (A j)).toReal :=
    Measurable.of_eval fun j => ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (hA j)).comp measurable_superposition)
  have hae : (fun ω => WithLp.toLp 2 (fun j => (superposition ω (A j)).toReal)) =ᵐ[unitLaw]
      fun ω => ∑ z ∈ cellsMeeting T, X z (ω z) := by
    filter_upwards [ae_goodSet] with ω hω
    simp only [X]
    rw [← WithLp.toLp_sum]
    congr 1
    funext j
    rw [superposition_apply hω (hT j),
      ENNReal.toReal_sum fun z _ => cellProcess_apply_ne_top _ _]
    simp
  have hind : iIndepFun (fun z ω => X z (ω z)) unitLaw := iIndepFun_infinitePi hX
  rw [← charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map (measurable_toLp_fin m) hV]
  have e1 : (WithLp.toLp 2 ∘ fun ω : ℤ → ℕ × (ℕ → ℝ) => fun j => (superposition ω (A j)).toReal)
      = fun ω => WithLp.toLp 2 (fun j => (superposition ω (A j)).toReal) := rfl
  let Y : ℤ → (ℤ → ℕ × (ℕ → ℝ)) → EuclideanSpace ℝ (Fin m) := fun z ω => X z (ω z)
  have hind' : iIndepFun ((cellsMeeting T).restrict Y) unitLaw := by
    have h := hind.precomp (g := ((↑) : (cellsMeeting T) → ℤ)) Subtype.val_injective
    exact h
  have hsum := hind'.charFun_map_fun_finsetSum_eq_prod (X := Y) (s := cellsMeeting T)
    (fun z _ => ((hX z).comp (measurable_pi_apply z)).aemeasurable)
  simp only [Y] at hsum
  rw [e1, Measure.map_congr hae, hsum, Finset.prod_apply]
  have hcell : ∀ z, unitLaw.map (fun ω => X z (ω z)) = (cellLaw z).map (X z) := by
    intro z
    have e : (fun ω : ℤ → ℕ × (ℕ → ℝ) => X z (ω z)) = X z ∘ (fun ω => ω z) := rfl
    rw [e, ← Measure.map_map (hX z) (measurable_pi_apply z), unitLaw, Measure.infinitePi_map_eval]
  simp_rw [hcell]
  simp only [X]
  simp_rw [charFun_cell A hA hd]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_sum, charFun_map_cast_poissonMeasure, ← Finset.sum_mul,
    ← sum_cellMeasure (hA j) (hT j)]
  push_cast
  rfl

private lemma hasLaw_counts_superposition {m : ℕ} (A : Fin m → Set ℝ)
    (hA : ∀ j, MeasurableSet (A j)) (hAb : ∀ j, Bornology.IsBounded (A j))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    HasLaw (fun ω j => superposition ω (A j))
      (Measure.pi fun j => (poissonMeasure (volume (A j)).toNNReal).map
        (Nat.cast : ℕ → ℝ≥0∞)) unitLaw := by
  have hV : Measurable fun ω : ℤ → ℕ × (ℕ → ℝ) => fun j => (superposition ω (A j)).toReal :=
    Measurable.of_eval fun j => ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (hA j)).comp measurable_superposition)
  have h1 : HasLaw (fun ω j => (superposition ω (A j)).toReal)
      (Measure.pi fun j => (poissonMeasure (volume (A j)).toNNReal).map (Nat.cast : ℕ → ℝ))
      unitLaw := ⟨hV.aemeasurable, map_counts_superposition A hA hAb hd⟩
  have hof : Measurable fun c : Fin m → ℝ => fun j => ENNReal.ofReal (c j) :=
    Measurable.of_eval fun j => ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  have h2 : HasLaw (fun c : Fin m → ℝ => fun j => ENNReal.ofReal (c j))
      (Measure.pi fun j => (poissonMeasure (volume (A j)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞))
      (Measure.pi fun j => (poissonMeasure (volume (A j)).toNNReal).map (Nat.cast : ℕ → ℝ)) := by
    refine ⟨hof.aemeasurable, ?_⟩
    rw [Measure.pi_map_pi (fun _ => ENNReal.measurable_ofReal.aemeasurable)]
    congr 1
    funext j
    rw [Measure.map_map ENNReal.measurable_ofReal measurable_from_nat]
    congr 1
    funext n
    simp
  refine (h2.comp h1).congr ?_
  filter_upwards [ae_goodSet] with ω hω
  funext j
  obtain ⟨T, hT⟩ := exists_subset_Icc_of_isBounded (hAb j)
  have hne : superposition ω (A j) ≠ ∞ := by
    rw [superposition_apply hω hT]
    exact ENNReal.sum_ne_top.2 fun z _ => cellProcess_apply_ne_top _ _
  simp [ENNReal.ofReal_toReal hne]

private theorem exists_isUnitPoissonProcess :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure ℝ),
      IsUnitPoissonProcess P' η := by
  refine ⟨ℤ → ℕ × (ℕ → ℝ), inferInstance, unitLaw, superposition, ?_,
    measurable_superposition.aemeasurable,
    ae_goodSet.mono fun ω hω => isLocallyFiniteCounting_superposition hω, ?_, ?_⟩
  · infer_instance
  · intro A hA hb
    have h := hasLaw_counts_superposition (fun _ : Fin 1 => A) (fun _ => hA) (fun _ => hb)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    exact (measurePreserving_eval _ 0).comp_hasLaw h
  · intro m A hA hd
    have h := hasLaw_counts_superposition A (fun j => (hA j).1) (fun j => (hA j).2) hd
    exact (iIndepFun_iff_hasLaw_pi_pi fun j => (measurePreserving_eval _ j).comp_hasLaw h).2 h

end Existence

/-! ### Cells of mesh `1 / n` covering `[-n, n)` -/

/-- The integer offset of the cell `j` at level `n`. -/
private def cellOffset (n : ℕ) (j : Fin (2 * n ^ 2)) : ℤ :=
  (j : ℤ) - (n : ℤ) ^ 2

/-- The left end point of the cell `j` at level `n`. -/
private noncomputable def cellPoint (n : ℕ) (j : Fin (2 * n ^ 2)) : ℝ :=
  (cellOffset n j : ℝ) / n

/-- The cell `j` at level `n`: the interval `[o / n, (o + 1) / n)` of its offset `o`. -/
private noncomputable def cell (n : ℕ) (j : Fin (2 * n ^ 2)) : Set ℝ :=
  Set.Ico (cellPoint n j) (((cellOffset n j : ℝ) + 1) / n)

private lemma measurableSet_cell (n : ℕ) (j : Fin (2 * n ^ 2)) : MeasurableSet (cell n j) :=
  measurableSet_Ico

private lemma isBounded_cell (n : ℕ) (j : Fin (2 * n ^ 2)) : Bornology.IsBounded (cell n j) :=
  Metric.isBounded_Ico _ _

private lemma mem_cell_iff {n : ℕ} (hn : 0 < n) (j : Fin (2 * n ^ 2)) (x : ℝ) :
    x ∈ cell n j ↔ ⌊(n : ℝ) * x⌋ = cellOffset n j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [cell, cellPoint, Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hn', lt_div_iff₀ hn',
    mul_comm x]

private lemma cellOffset_injective (n : ℕ) : Function.Injective (cellOffset n) := by
  intro i j h
  simp only [cellOffset, sub_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

private lemma disjoint_cell {n : ℕ} (hn : 0 < n) {i j : Fin (2 * n ^ 2)} (hij : i ≠ j) :
    Disjoint (cell n i) (cell n j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rw [mem_cell_iff hn] at hi hj
  exact hij (cellOffset_injective n (hi.symm.trans hj))

private lemma cellPoint_mem {n : ℕ} (hn : 0 < n) (j : Fin (2 * n ^ 2)) : cellPoint n j ∈ cell n j :=
  ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.2 hn)⟩

private lemma abs_sub_cellPoint {n : ℕ} {j : Fin (2 * n ^ 2)} {x : ℝ} (hx : x ∈ cell n j) :
    |x - cellPoint n j| < 1 / n := by
  obtain ⟨h1, h2⟩ := hx
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  have : ((cellOffset n j : ℝ) + 1) / n = cellPoint n j + 1 / n := by
    rw [cellPoint]
    ring
  linarith

private lemma exists_mem_cell {n : ℕ} (hn : 0 < n) {x : ℝ} (h1 : -(n : ℝ) ≤ x) (h2 : x < n) :
    ∃ j, x ∈ cell n j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hz1 : -((n : ℤ) ^ 2) ≤ ⌊(n : ℝ) * x⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith
  have hz2 : ⌊(n : ℝ) * x⌋ < (n : ℤ) ^ 2 := by
    rw [Int.floor_lt]
    push_cast
    nlinarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = ⌊(n : ℝ) * x⌋ + (n : ℤ) ^ 2 :=
    ⟨(⌊(n : ℝ) * x⌋ + (n : ℤ) ^ 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hzlt : z < 2 * n ^ 2 := by
    have : (z : ℤ) < 2 * (n : ℤ) ^ 2 := by omega
    exact_mod_cast this
  refine ⟨⟨z, hzlt⟩, ?_⟩
  rw [mem_cell_iff hn, cellOffset]
  simp only
  omega

/-! ### Counts and discretization -/

/-- The cell counts at level `n` of a measure. -/
private noncomputable def counts (n : ℕ) (μ : Measure ℝ) (j : Fin (2 * n ^ 2)) : ℕ :=
  ⌊(μ (cell n j)).toReal⌋₊

private lemma measurable_counts (n : ℕ) : Measurable (counts n) :=
  Measurable.of_eval fun j =>
    (Measure.measurable_coe (measurableSet_cell n j)).ennreal_toReal.nat_floor

private lemma IsLocallyFiniteCounting.apply_cell {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ)
    (n : ℕ) (j : Fin (2 * n ^ 2)) : μ (cell n j) = counts n μ j := by
  obtain ⟨k, hk⟩ := hμ.exists_nat (isBounded_cell n j)
  rw [counts, hk, floor_toReal_natCast]

/-- The discretization at level `n` of a count vector: its counts at the left end points. -/
private noncomputable def discretize (n : ℕ) (k : Fin (2 * n ^ 2) → ℕ) : Measure ℝ :=
  ∑ j, k j • Measure.dirac (cellPoint n j)

private lemma discretize_apply_cell {n : ℕ} (hn : 0 < n) (k : Fin (2 * n ^ 2) → ℕ)
    (i : Fin (2 * n ^ 2)) : discretize n k (cell n i) = k i := by
  classical
  have hi := measurableSet_cell n i
  simp only [discretize, sum_apply, smul_apply, nsmul_eq_mul, Measure.dirac_apply' _ hi]
  rw [Finset.sum_eq_single i]
  · simp [cellPoint_mem hn i]
  · intro j _ hji
    have : cellPoint n j ∉ cell n i := fun h =>
      Set.disjoint_left.1 (disjoint_cell hn hji) (cellPoint_mem hn j) h
    simp [this]
  · simp

private lemma isFinCounting_discretize (n : ℕ) (k : Fin (2 * n ^ 2) → ℕ) :
    IsFinCounting (discretize n k) :=
  isFinCounting_sum _ _ fun j _ => ⟨Multiset.replicate (k j) (cellPoint n j), by simp⟩

/-! ### Matching cell counts give vague convergence -/

/-- The cells at level `n` whose left end point lies in `[-(R + 1), R + 1]`. -/
private noncomputable def nearCells (n : ℕ) (R : ℝ) : Finset (Fin (2 * n ^ 2)) :=
  Finset.univ.filter fun j => |cellPoint n j| ≤ R + 1

/-- The union of the cells `nearCells n R`. -/
private noncomputable def nearUnion (n : ℕ) (R : ℝ) : Set ℝ :=
  ⋃ j ∈ nearCells n R, cell n j

private lemma measurableSet_nearUnion (n : ℕ) (R : ℝ) : MeasurableSet (nearUnion n R) :=
  Finset.measurableSet_biUnion _ fun j _ => measurableSet_cell n j

private lemma measure_nearUnion {n : ℕ} (hn : 0 < n) (R : ℝ) (ρ : Measure ℝ) :
    ρ (nearUnion n R) = ∑ j ∈ nearCells n R, ρ (cell n j) :=
  measure_biUnion_finset (fun _ _ _ _ hij => disjoint_cell hn hij)
    fun j _ => measurableSet_cell n j

private lemma nearUnion_subset {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    nearUnion n R ⊆ Set.Icc (-(R + 2)) (R + 2) := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
  have hj' : |cellPoint n j| ≤ R + 1 := (Finset.mem_filter.1 hj).2
  have h1 := abs_sub_cellPoint hxj
  have hn' : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hn
  rw [abs_le] at hj'
  rw [abs_lt] at h1
  constructor <;> linarith

private lemma abs_integral_sub_cellSum_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hnR : R + 2 < n)
    {f : ℝ → ℝ} (hf : Continuous f) (hR : ∀ x, R < |x| → f x = 0) {ε : ℝ}
    (hfε : ∀ x y, |x - y| < 1 / (n : ℝ) → |f x - f y| ≤ ε)
    {ρ : Measure ℝ} (hρ : ∀ j, ρ (cell n j) ≠ ∞) :
    |∫ x, f x ∂ρ - ∑ j ∈ nearCells n R, f (cellPoint n j) * (ρ (cell n j)).toReal| ≤
      ε * (ρ (nearUnion n R)).toReal := by
  classical
  set J := nearCells n R
  set W := nearUnion n R
  let g : ℝ → ℝ := fun x => ∑ j ∈ J, f (cellPoint n j) * (cell n j).indicator 1 x
  have hWm := measurableSet_nearUnion n R
  have hWfin : ρ W ≠ ∞ := by
    rw [measure_nearUnion hn]
    exact ENNReal.sum_ne_top.2 fun j _ => hρ j
  have hn1 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hn
  -- pointwise comparison of `f` with the step function `g`
  have hpt : ∀ x, |f x - g x| ≤ ε * W.indicator 1 x := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      have hg : g x = f (cellPoint n j) := by
        simp only [g]
        rw [Finset.sum_eq_single j]
        · simp [Set.indicator_of_mem hxj]
        · intro i _ hij
          have : x ∉ cell n i := fun h => Set.disjoint_left.1 (disjoint_cell hn hij) h hxj
          simp [Set.indicator_of_notMem this]
        · intro h
          exact absurd hj h
      rw [hg, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hfε _ _ (abs_sub_cellPoint hxj)
    · have hg : g x = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have : x ∉ cell n j := fun h => hx (Set.mem_iUnion₂.2 ⟨j, hj, h⟩)
        simp [Set.indicator_of_notMem this]
      have hfx : f x = 0 := by
        refine hR x (lt_of_not_ge fun hxR => hx ?_)
        rw [abs_le] at hxR
        obtain ⟨j, hxj⟩ := exists_mem_cell hn (x := x) (by linarith) (by linarith)
        have h1 := abs_sub_cellPoint hxj
        refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hxj⟩
        rw [abs_lt] at h1
        rw [abs_le]
        constructor <;> linarith
      rw [hg, hfx, Set.indicator_of_notMem hx]
      simp
  have hind : ∀ j, Integrable ((cell n j).indicator (1 : ℝ → ℝ)) ρ := fun j =>
    (integrable_indicator_iff (measurableSet_cell n j)).2
      (integrableOn_const (C := (1 : ℝ)) (hρ j))
  have hg_int : Integrable g ρ :=
    integrable_finsetSum _ fun j _ => (hind j).const_mul _
  have hW_int : Integrable (fun x => ε * W.indicator (1 : ℝ → ℝ) x) ρ :=
    ((integrable_indicator_iff hWm).2 (integrableOn_const (C := (1 : ℝ)) hWfin)).const_mul ε
  have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_one.indicator (measurableSet_cell n j))
  have hdiff_int : Integrable (fun x => f x - g x) ρ :=
    hW_int.mono' (hf.measurable.sub hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hpt x)
  have hgint : ∫ x, g x ∂ρ = ∑ j ∈ J, f (cellPoint n j) * (ρ (cell n j)).toReal := by
    simp only [g]
    rw [integral_finsetSum _ fun j _ => (hind j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator_one (measurableSet_cell n j), measureReal_def]
  have hf_int : Integrable f ρ :=
    (hdiff_int.add hg_int).congr (Eventually.of_forall fun x => by simp)
  have hsplit : ∫ x, f x ∂ρ = ∫ x, (f x - g x) ∂ρ + ∫ x, g x ∂ρ := by
    rw [← integral_add hdiff_int hg_int]
    simp
  rw [hsplit, hgint, add_sub_cancel_right]
  calc |∫ x, (f x - g x) ∂ρ| ≤ ∫ x, |f x - g x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ε * W.indicator 1 x ∂ρ :=
        integral_mono hdiff_int.abs hW_int hpt
    _ = ε * (ρ W).toReal := by
        rw [integral_const_mul, integral_indicator_one hWm, measureReal_def]

private lemma tendsto_integral_of_apply_cell {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ)
    {ν : ℕ → Measure ℝ} (hν : ∀ n j, ν n (cell n j) = μ (cell n j)) (f : ℝ →C_c ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → f x = 0 := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      f.hasCompactSupport.isCompact.isBounded
    refine ⟨max R 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun hxs => ?_⟩
    have h := hR hxs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    linarith [le_max_left R 0]
  have huc := Metric.uniformContinuous_iff.1
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)
  have hcellfin : ∀ n j, μ (cell n j) ≠ ∞ := fun n j => by
    rw [hμ.apply_cell n j]
    exact ENNReal.natCast_ne_top _
  set M := (μ (Set.Icc (-(R + 2)) (R + 2))).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hW0 : μ (Set.Icc (-(R + 2)) (R + 2)) ≠ ∞ := by
    obtain ⟨k, hk⟩ := hμ.exists_nat (Metric.isBounded_Icc _ _)
    rw [hk]
    exact ENNReal.natCast_ne_top _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (M + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδf⟩ := huc ε' hε'pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R + 2) (1 / δ))
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : R + 2 < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) hNn
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hnδ : 1 / (n : ℝ) < δ := by
    have h1 : 1 / δ < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) hNn
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hfε : ∀ x y, |x - y| < 1 / (n : ℝ) → |f x - f y| ≤ ε' := fun x y hxy =>
    (hδf (by rw [Real.dist_eq]; linarith)).le
  have hν' : ∀ j, ν n (cell n j) ≠ ∞ := fun j => by
    rw [hν]
    exact hcellfin n j
  have h1 := abs_integral_sub_cellSum_le (f := fun x => f x) hn0 hnR f.continuous hR hfε hν'
  have h2 := abs_integral_sub_cellSum_le (f := fun x => f x) hn0 hnR f.continuous hR hfε
    (hcellfin n)
  have hsum : ∑ j ∈ nearCells n R, f (cellPoint n j) * (ν n (cell n j)).toReal =
      ∑ j ∈ nearCells n R, f (cellPoint n j) * (μ (cell n j)).toReal := by
    simp_rw [hν]
  have hW : ν n (nearUnion n R) = μ (nearUnion n R) := by
    rw [measure_nearUnion hn0, measure_nearUnion hn0]
    simp_rw [hν]
  have hWM : (μ (nearUnion n R)).toReal ≤ M :=
    ENNReal.toReal_mono hW0 (measure_mono (nearUnion_subset (by omega) R))
  rw [hsum, hW] at h1
  rw [Real.dist_eq]
  set S := ∑ j ∈ nearCells n R, f (cellPoint n j) * (μ (cell n j)).toReal
  have htri : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| ≤
      |∫ x, f x ∂(ν n) - S| + |∫ x, f x ∂μ - S| := by
    have := abs_sub_le (∫ x, f x ∂(ν n)) S (∫ x, f x ∂μ)
    rwa [abs_sub_comm S] at this
  have hfin : ε' * (μ (nearUnion n R)).toReal + ε' * (μ (nearUnion n R)).toReal ≤
      ε' * M + ε' * M := by gcongr
  have hlt : ε' * M + ε' * M < ε := by
    rw [hε']
    have hM1 : 0 < M + 1 := by linarith
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Oscillation of a vaguely continuous functional -/

private lemma tendsto_vague_iff {ν : ℕ → Measure ℝ} {μ : Measure ℝ} :
    Tendsto ν atTop (@nhds _ vagueTopology μ) ↔
      ∀ f : ℝ →C_c ℝ, Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h : @nhds _ vagueTopology μ = Filter.comap (fun μ (f : ℝ →C_c ℝ) => ∫ x, f x ∂μ)
      (𝓝 fun f : ℝ →C_c ℝ => ∫ x, f x ∂μ) := @nhds_induced _ _ _ _ μ
  rw [h, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private lemma tendsto_comp_of_apply_cell {F : Measure ℝ → ℝ}
    (hF : @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ})
    {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ) {ν : ℕ → Measure ℝ}
    (hνS : ∀ n, IsLocallyFiniteCounting (ν n)) (hν : ∀ n j, ν n (cell n j) = μ (cell n j)) :
    Tendsto (fun n => F (ν n)) atTop (𝓝 (F μ)) := by
  let _ : TopologicalSpace (Measure ℝ) := vagueTopology
  have h : Tendsto ν atTop (𝓝[{μ | IsLocallyFiniteCounting μ}] μ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_vague_iff.2 fun f => tendsto_integral_of_apply_cell hμ hν f,
      Eventually.of_forall hνS⟩
  exact (hF μ hμ).tendsto.comp h

private lemma tendsto_discretize_counts {F : Measure ℝ → ℝ}
    (hF : @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ})
    {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ) :
    Tendsto (fun n => F (discretize n (counts n μ))) atTop (𝓝 (F μ)) := by
  refine tendsto_comp_of_apply_cell hF hμ
    (fun n => (isFinCounting_discretize n _).isLocallyFiniteCounting) fun n j => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd j.2 (by simp)
  · rw [discretize_apply_cell hn, hμ.apply_cell]

/-- The oscillation of `F` over the locally finite counting measures with cell counts `k` at
level `n`, measured from the discretization of `k`. -/
private noncomputable def osc (F : Measure ℝ → ℝ) (n : ℕ) (k : Fin (2 * n ^ 2) → ℕ) : ℝ :=
  ⨆ ν : {ν : Measure ℝ // IsLocallyFiniteCounting ν ∧ counts n ν = k},
    |F ν - F (discretize n k)|

private lemma osc_nonneg (F : Measure ℝ → ℝ) (n : ℕ) (k : Fin (2 * n ^ 2) → ℕ) : 0 ≤ osc F n k :=
  Real.iSup_nonneg fun _ => abs_nonneg _

private lemma abs_sub_le_two_mul {F : Measure ℝ → ℝ} {C : ℝ} (hC : ∀ μ, |F μ| ≤ C)
    (μ ν : Measure ℝ) :
    |F μ - F ν| ≤ 2 * C := by
  calc |F μ - F ν| ≤ |F μ| + |F ν| := abs_sub _ _
    _ ≤ 2 * C := by linarith [hC μ, hC ν]

private lemma osc_le {F : Measure ℝ → ℝ} {C : ℝ} (hC : ∀ μ, |F μ| ≤ C) (n : ℕ)
    (k : Fin (2 * n ^ 2) → ℕ) : osc F n k ≤ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  exact Real.iSup_le (fun ν => abs_sub_le_two_mul hC _ _) (by linarith)

private lemma le_osc {F : Measure ℝ → ℝ} {C : ℝ} (hC : ∀ μ, |F μ| ≤ C) (n : ℕ) {ν : Measure ℝ}
    (hν : IsLocallyFiniteCounting ν) :
    |F ν - F (discretize n (counts n ν))| ≤ osc F n (counts n ν) := by
  refine le_ciSup (f := fun ν' : {ν' : Measure ℝ // IsLocallyFiniteCounting ν' ∧
    counts n ν' = counts n ν} => |F ν' - F (discretize n (counts n ν))|) ?_ ⟨ν, hν, rfl⟩
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨ν', rfl⟩
  exact abs_sub_le_two_mul hC _ _

private lemma tendsto_osc {F : Measure ℝ → ℝ}
    (hF : @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ})
    {μ : Measure ℝ} (hμ : IsLocallyFiniteCounting μ) :
    Tendsto (fun n => osc F n (counts n μ)) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ ν : {ν : Measure ℝ // IsLocallyFiniteCounting ν ∧
      counts n ν = counts n μ},
      osc F n (counts n μ) - 1 / ((n : ℝ) + 1) < |F ν - F (discretize n (counts n μ))| := by
    intro n
    have : Nonempty {ν : Measure ℝ // IsLocallyFiniteCounting ν ∧ counts n ν = counts n μ} :=
      ⟨⟨μ, hμ, rfl⟩⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_lt_of_lt_ciSup (by unfold osc at *; linarith)
  choose ν hν using hex
  have h1 : Tendsto (fun n => F (ν n : Measure ℝ)) atTop (𝓝 (F μ)) := by
    refine tendsto_comp_of_apply_cell hF hμ (fun n => (ν n).2.1) fun n j => ?_
    rw [(ν n).2.1.apply_cell, hμ.apply_cell, (ν n).2.2]
  have h2 := tendsto_discretize_counts hF hμ
  have h3 : Tendsto (fun n => |F (ν n : Measure ℝ) - F (discretize n (counts n μ))|) atTop
      (𝓝 0) := by
    simpa using (h1.sub h2).abs
  have h4 : Tendsto (fun n : ℕ => |F (ν n : Measure ℝ) - F (discretize n (counts n μ))| +
      1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using h3.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
    (fun n => osc_nonneg F n _) (fun n => by linarith [hν n])

private lemma aestronglyMeasurable_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ → ℝ}
    (hF : @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ})
    {ζ : Ω → Measure ℝ} (hζS : ∀ᵐ ω ∂P, IsLocallyFiniteCounting (ζ ω))
    (hζc : ∀ n, AEMeasurable (fun ω => counts n (ζ ω)) P) :
    AEStronglyMeasurable (fun ω => F (ζ ω)) P := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => F (discretize n (counts n (ζ ω)))) (fun n => ?_) ?_
  · exact ((measurable_of_countable fun k => F (discretize n k)).comp_aemeasurable
      (hζc n)).aestronglyMeasurable
  · filter_upwards [hζS] with ω hω
    exact tendsto_discretize_counts hF hω

/-! ### The unfolded process -/

private lemma unfoldedProcess_apply {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (s : Set ℝ) :
    unfoldedProcess ρ E X N ω s =
      ∑ k ∈ Finset.Icc 1 N, s.indicator 1 ((N : ℝ) * ρ E * (X k ω - E)) := by
  simp [unfoldedProcess]

private lemma isLocallyFiniteCounting_unfoldedProcess {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : IsLocallyFiniteCounting (unfoldedProcess ρ E X N ω) :=
  (isFinCounting_sum _ _ fun _ _ => isFinCounting_dirac _).isLocallyFiniteCounting

private lemma counts_unfoldedProcess {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) (n : ℕ) (j : Fin (2 * n ^ 2)) :
    (counts n (unfoldedProcess ρ E X N ω) j : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (cell n j).indicator (1 : ℝ → ℝ) ((N : ℝ) * ρ E * (X k ω - E)) := by
  classical
  rw [counts, unfoldedProcess_apply _ _ _ _ _ (cell n j)]
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, Finset.sum_boole, floor_toReal_natCast]

private lemma aemeasurable_counts_unfoldedProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ : ℝ → ℝ) (E : ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) (N n : ℕ) :
    AEMeasurable (fun ω => counts n (unfoldedProcess ρ E X N ω)) P := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  simp_rw [counts, unfoldedProcess_apply _ _ _ _ _ (cell n j)]
  refine ENNReal.measurable_toReal.nat_floor.comp_aemeasurable ?_
  refine Finset.aemeasurable_fun_sum _ fun k _ => ?_
  exact ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_one).indicator
    (measurableSet_cell n j)).comp_aemeasurable
    ((measurable_const.mul (measurable_id.sub measurable_const)).comp_aemeasurable (hX k))

/-! ### Count vectors as points of a Euclidean space -/

/-- A count vector as a point of `ℝ^m`. -/
private noncomputable def embedNat {m : ℕ} (k : Fin m → ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j => (k j : ℝ)

private lemma isClosedEmbedding_embedNat (m : ℕ) :
    Topology.IsClosedEmbedding (embedNat (m := m)) := by
  refine Metric.isClosedEmbedding_of_pairwise_le_dist one_pos fun k k' hkk' => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hkk'
  have h1 : (1 : ℝ) ≤ |(k j : ℝ) - k' j| := by
    have : (k j : ℤ) ≠ k' j := by exact_mod_cast hj
    have h := Int.one_le_abs (sub_ne_zero.2 this)
    exact_mod_cast h
  calc (1 : ℝ) ≤ |(k j : ℝ) - k' j| := h1
    _ = dist ((embedNat k).ofLp j) ((embedNat k').ofLp j) := by simp [embedNat, Real.dist_eq]
    _ ≤ dist (embedNat k) (embedNat k') := PiLp.dist_apply_le _ _ _

private lemma exists_extension_embedNat {m : ℕ} (G : (Fin m → ℕ) → ℝ) {C : ℝ}
    (hG : ∀ k, |G k| ≤ C) :
    ∃ G' : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ,
      ∀ k, G' (embedNat k) = G k := by
  let Gb : BoundedContinuousFunction (Fin m → ℕ) ℝ :=
    BoundedContinuousFunction.mkOfDiscrete G (2 * C) fun x y => by
    rw [Real.dist_eq]
    calc |G x - G y| ≤ |G x| + |G y| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hG x, hG y]
  obtain ⟨G', -, hG'⟩ :=
    Gb.exists_extension_norm_eq_of_isClosedEmbedding (isClosedEmbedding_embedNat m)
  exact ⟨G', fun k => by simpa [Gb] using congrFun hG' k⟩

private lemma toReal_volume_cell {n : ℕ} (hn : 0 < n) (j : Fin (2 * n ^ 2)) :
    ((volume (cell n j)).toNNReal : ℝ) = 1 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [cell, Real.volume_Ico, ENNReal.coe_toNNReal_eq_toReal, cellPoint]
  rw [ENNReal.toReal_ofReal (by rw [sub_nonneg]; gcongr; linarith)]
  field_simp
  ring

/-! ### The law of the counts of a unit Poisson process -/

private lemma charFun_counts_eta {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {η : Ω' → Measure ℝ} (hη : IsUnitPoissonProcess P' η) {n : ℕ} (hn : 0 < n)
    (t : EuclideanSpace ℝ (Fin (2 * n ^ 2))) :
    charFun (P'.map fun ω => embedNat (counts n (η ω))) t =
      ∏ j, Complex.exp (((1 / n : ℝ) : ℂ) * (Complex.exp (t j * Complex.I) - 1)) := by
  have hc : ∀ j, HasLaw (fun ω => (counts n (η ω) j : ℝ))
      ((poissonMeasure (volume (cell n j)).toNNReal).map (Nat.cast : ℕ → ℝ)) P' := fun j =>
    (hasLaw_map measurable_from_nat.aemeasurable).comp
      (hasLaw_floor_count hη (measurableSet_cell n j) (isBounded_cell n j))
  have hind : iIndepFun (fun j ω => (counts n (η ω) j : ℝ)) P' := by
    have h := hη.2.2.2.2 (2 * n ^ 2) (cell n)
      (fun j => ⟨measurableSet_cell n j, isBounded_cell n j⟩) (fun i j hij => disjoint_cell hn hij)
    exact h.comp (fun _ x => ((⌊x.toReal⌋₊ : ℕ) : ℝ))
      (fun _ => measurable_from_nat.comp ENNReal.measurable_toReal.nat_floor)
  have hjoint := hind.hasLaw_pi hc
  have hmap : P'.map (fun ω => embedNat (counts n (η ω))) =
      (Measure.pi fun j => (poissonMeasure (volume (cell n j)).toNNReal).map
        (Nat.cast : ℕ → ℝ)).map (WithLp.toLp 2) := by
    rw [← hjoint.map_eq, AEMeasurable.map_map_of_aemeasurable
      (measurable_toLp_fin _).aemeasurable hjoint.aemeasurable]
    rfl
  rw [hmap, charFun_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [charFun_map_cast_poissonMeasure, toReal_volume_cell hn]

/-! ### The law of the counts of the unfolded process -/

/-- The indicator vector of the cells at level `n` that contain the unfolded point of `x`. -/
private noncomputable def cellVector (n N : ℕ) (ρ : ℝ → ℝ) (E x : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n ^ 2)) :=
  WithLp.toLp 2 fun j => (cell n j).indicator (1 : ℝ → ℝ) ((N : ℝ) * ρ E * (x - E))

private lemma measurable_unfold (N : ℕ) (ρ : ℝ → ℝ) (E : ℝ) :
    Measurable fun x : ℝ => (N : ℝ) * ρ E * (x - E) :=
  measurable_const.mul (measurable_id.sub measurable_const)

private lemma measurable_cellVector (n N : ℕ) (ρ : ℝ → ℝ) (E : ℝ) :
    Measurable (cellVector n N ρ E) :=
  (measurable_toLp_fin _).comp (Measurable.of_eval fun j =>
    (measurable_one.indicator (measurableSet_cell n j)).comp (measurable_unfold N ρ E))

private lemma embedNat_counts_unfoldedProcess {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ) (X : ℕ → Ω → ℝ)
    (N n : ℕ) (ω : Ω) :
    embedNat (counts n (unfoldedProcess ρ E X N ω)) =
      ∑ k ∈ Finset.Icc 1 N, cellVector n N ρ E (X k ω) := by
  simp only [embedNat, cellVector]
  rw [← WithLp.toLp_sum]
  congr 1
  funext j
  rw [counts_unfoldedProcess]
  simp

private lemma charFun_cellVector {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (N : ℕ) (ρ : ℝ → ℝ) (E : ℝ) (t : EuclideanSpace ℝ (Fin (2 * n ^ 2))) :
    charFun (μ.map (cellVector n N ρ E)) t =
      1 + ∑ j, ((μ {x | (N : ℝ) * ρ E * (x - E) ∈ cell n j}).toReal : ℂ) *
        (Complex.exp (t j * Complex.I) - 1) := by
  classical
  set S : Fin (2 * n ^ 2) → Set ℝ := fun j => {x | (N : ℝ) * ρ E * (x - E) ∈ cell n j}
  have hS : ∀ j, MeasurableSet (S j) := fun j => measurable_unfold N ρ E (measurableSet_cell n j)
  have hpt : ∀ x, Complex.exp (((inner ℝ (cellVector n N ρ E x) t : ℝ) : ℂ) * Complex.I) =
      1 + ∑ j, (S j).indicator (fun _ => Complex.exp (t j * Complex.I) - 1) x := by
    intro x
    have hinner : inner ℝ (cellVector n N ρ E x) t =
        ∑ j, (cell n j).indicator (1 : ℝ → ℝ) ((N : ℝ) * ρ E * (x - E)) * t j := by
      simp [cellVector, PiLp.inner_apply, mul_comm]
    by_cases hy : ∃ j, (N : ℝ) * ρ E * (x - E) ∈ cell n j
    · obtain ⟨j₀, hj₀⟩ := hy
      have hmem : ∀ j, x ∈ S j ↔ j = j₀ := by
        intro j
        constructor
        · intro hj
          by_contra hne
          exact Set.disjoint_left.1 (disjoint_cell hn hne) hj hj₀
        · rintro rfl
          exact hj₀
      have hind : ∀ j, (cell n j).indicator (1 : ℝ → ℝ) ((N : ℝ) * ρ E * (x - E)) =
          if j = j₀ then 1 else 0 := by
        intro j
        by_cases h : j = j₀
        · subst h
          simp [Set.indicator_of_mem hj₀]
        · have : (N : ℝ) * ρ E * (x - E) ∉ cell n j := fun hj => h ((hmem j).1 hj)
          simp [h, Set.indicator_of_notMem this]
      rw [hinner]
      simp only [hind, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem ((hmem j₀).2 rfl)]
        ring
      · intro j _ hj
        exact Set.indicator_of_notMem (fun h => hj ((hmem j).1 h)) _
      · simp
    · simp only [not_exists] at hy
      have hind : ∀ j, (cell n j).indicator (1 : ℝ → ℝ) ((N : ℝ) * ρ E * (x - E)) = 0 :=
        fun j => Set.indicator_of_notMem (hy j) _
      rw [hinner]
      simp only [hind, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, Complex.exp_zero]
      rw [Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (show x ∉ S j from hy j) _,
        add_zero]
  rw [charFun_apply, integral_map (measurable_cellVector n N ρ E).aemeasurable
    (by fun_prop)]
  simp_rw [hpt]
  have hint : ∀ j, Integrable ((S j).indicator fun _ => Complex.exp (t j * Complex.I) - 1) μ :=
    fun j => (integrable_const _).indicator (hS j)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hint j),
    integral_finsetSum _ fun j _ => hint j]
  simp only [integral_const, integral_indicator_const _ (hS _), Complex.real_smul,
    measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one, one_mul, S]

private lemma charFun_counts_unfoldedProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ : ℝ → ℝ} {E : ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x => ENNReal.ofReal (ρ x)) P)
    {n : ℕ} (hn : 0 < n) (N : ℕ) (t : EuclideanSpace ℝ (Fin (2 * n ^ 2))) :
    charFun (P.map fun ω => embedNat (counts n (unfoldedProcess ρ E X N ω))) t =
      (1 + ∑ j, (((volume.withDensity fun x => ENNReal.ofReal (ρ x))
        {x | (N : ℝ) * ρ E * (x - E) ∈ cell n j}).toReal : ℂ) *
          (Complex.exp (t j * Complex.I) - 1)) ^ N := by
  set μρ := volume.withDensity fun x => ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μρ := by
    rw [← (hlaw 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hlaw 0).aemeasurable).2 inferInstance
  simp_rw [embedNat_counts_unfoldedProcess]
  have hindV : iIndepFun (fun k ω => cellVector n N ρ E (X k ω)) P :=
    hind.comp (fun _ => cellVector n N ρ E) (fun _ => measurable_cellVector n N ρ E)
  have hrestrict : iIndepFun ((Finset.Icc 1 N).restrict
      fun k ω => cellVector n N ρ E (X k ω)) P := by
    have h := hindV.precomp (g := ((↑) : Finset.Icc 1 N → ℕ)) Subtype.val_injective
    exact h
  rw [hrestrict.charFun_map_fun_finsetSum_eq_prod (X := fun k ω => cellVector n N ρ E (X k ω))
    (fun k _ => (measurable_cellVector n N ρ E).comp_aemeasurable (hlaw k).aemeasurable),
    Finset.prod_apply]
  have hk : ∀ k, P.map (fun ω => cellVector n N ρ E (X k ω)) = μρ.map (cellVector n N ρ E) := by
    intro k
    rw [← (hlaw k).map_eq, AEMeasurable.map_map_of_aemeasurable
      (measurable_cellVector n N ρ E).aemeasurable (hlaw k).aemeasurable]
    rfl
  simp_rw [hk, charFun_cellVector hn N ρ E t]
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma tendsto_mul_measure_preimage {ρ : ℝ → ℝ} {E : ℝ}
    (hcont : ContinuousAt ρ E) (hpos : 0 < ρ E) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (N : ℝ) * ((volume.withDensity fun x => ENNReal.ofReal (ρ x))
      {x | (N : ℝ) * ρ E * (x - E) ∈ Set.Ico a b}).toReal) atTop (𝓝 (b - a)) := by
  set c := ρ E
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ := min (c / 2) (ε * c / (2 * (b - a + 1))) with hε₁
  have hba : 0 < b - a + 1 := by linarith
  have hε₁pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁c : ε₁ ≤ c / 2 := min_le_left _ _
  have hε₁e : ε₁ ≤ ε * c / (2 * (b - a + 1)) := min_le_right _ _
  obtain ⟨δ, hδ, hδρ⟩ := Metric.continuousAt_iff.1 hcont ε₁ hε₁pos
  set K := |a| + |b| + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / (δ * c))
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_left 1 N₀) hN
    linarith
  have hNc : 0 < (N : ℝ) * c := mul_pos hNpos hpos
  have hNbig : K / (δ * c) < N := by
    have : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    linarith
  -- the preimage is an interval
  have hset : {x | (N : ℝ) * c * (x - E) ∈ Set.Ico a b} =
      Set.Ico (E + a / (N * c)) (E + b / (N * c)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [← le_sub_iff_add_le', ← sub_lt_iff_lt_add', div_le_iff₀ hNc, lt_div_iff₀ hNc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  set V := (b - a) / ((N : ℝ) * c)
  have hV : 0 ≤ V := div_nonneg (by linarith) hNc.le
  have hvol : volume (Set.Ico (E + a / (N * c)) (E + b / (N * c))) = ENNReal.ofReal V := by
    rw [Real.volume_Ico]
    congr 1
    simp only [V]
    ring
  -- on the preimage the density is within `ε₁` of `ρ E`
  have hclose : ∀ x ∈ Set.Ico (E + a / (N * c)) (E + b / (N * c)),
      c - ε₁ < ρ x ∧ ρ x < c + ε₁ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hxE : |x - E| < δ := by
      have ha : -|a| / (N * c) ≤ a / (N * c) :=
        div_le_div_of_nonneg_right (neg_abs_le a) hNc.le
      have hb : b / (N * c) ≤ |b| / (N * c) := div_le_div_of_nonneg_right (le_abs_self b) hNc.le
      have hK : (|a| + |b|) / (N * c) < δ := by
        rw [div_lt_iff₀ hNc]
        rw [div_lt_iff₀ (mul_pos hδ hpos)] at hNbig
        nlinarith [abs_nonneg a, abs_nonneg b]
      have hsum : -((|a| + |b|) / (N * c)) ≤ -|a| / (N * c) := by
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg b]) hNc.le
      have hsum' : |b| / (N * c) ≤ (|a| + |b|) / (N * c) :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg a]) hNc.le
      rw [abs_lt]
      constructor <;> linarith
    have h := hδρ (show dist x E < δ by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith
  set μρ := volume.withDensity fun x => ENNReal.ofReal (ρ x)
  have hmeas : μρ (Set.Ico (E + a / (N * c)) (E + b / (N * c))) =
      ∫⁻ x in Set.Ico (E + a / (N * c)) (E + b / (N * c)), ENNReal.ofReal (ρ x) :=
    withDensity_apply _ measurableSet_Ico
  have hup : μρ (Set.Ico (E + a / (N * c)) (E + b / (N * c))) ≤
      ENNReal.ofReal ((c + ε₁) * V) := by
    rw [hmeas, ENNReal.ofReal_mul (by linarith), ← hvol, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (hclose x hx).2.le
  have hlow : ENNReal.ofReal ((c - ε₁) * V) ≤
      μρ (Set.Ico (E + a / (N * c)) (E + b / (N * c))) := by
    rw [hmeas, ENNReal.ofReal_mul (by linarith), ← hvol, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ico fun x hx =>
      ENNReal.ofReal_le_ofReal (hclose x hx).1.le
  have hfin : μρ (Set.Ico (E + a / (N * c)) (E + b / (N * c))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  set p := (μρ {x | (N : ℝ) * c * (x - E) ∈ Set.Ico a b}).toReal
  have hp_up : p ≤ (c + ε₁) * V := by
    simp only [p, hset]
    exact ENNReal.toReal_le_of_le_ofReal (by nlinarith) hup
  have hp_low : (c - ε₁) * V ≤ p := by
    simp only [p, hset]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlow
  have key1 : (N : ℝ) * ((c + ε₁) * V) = (b - a) + ε₁ * (b - a) / c := by
    simp only [V]
    field_simp
  have key2 : (N : ℝ) * ((c - ε₁) * V) = (b - a) - ε₁ * (b - a) / c := by
    simp only [V]
    field_simp
  have key3 : ε₁ * (b - a) / c < ε := by
    calc ε₁ * (b - a) / c ≤ (ε * c / (2 * (b - a + 1))) * (b - a) / c := by
          gcongr
      _ = ε * (b - a) / (2 * (b - a + 1)) := by
          field_simp
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
  have h1 : (N : ℝ) * p ≤ (b - a) + ε₁ * (b - a) / c := by
    rw [← key1]
    exact mul_le_mul_of_nonneg_left hp_up hNpos.le
  have h2 : (b - a) - ε₁ * (b - a) / c ≤ (N : ℝ) * p := by
    rw [← key2]
    exact mul_le_mul_of_nonneg_left hp_low hNpos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Convergence of the unfolded process -/

private lemma tendsto_integral_counts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ : ℝ → ℝ} {E : ℝ}
    (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x => ENNReal.ofReal (ρ x)) P)
    (hcont : ContinuousAt ρ E) (hpos : 0 < ρ E)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {η : Ω' → Measure ℝ}
    (hη : IsUnitPoissonProcess P' η) {n : ℕ} (hn : 0 < n) (G : (Fin (2 * n ^ 2) → ℕ) → ℝ)
    {C : ℝ} (hG : ∀ k, |G k| ≤ C) :
    Tendsto (fun N => ∫ ω, G (counts n (unfoldedProcess ρ E X N ω)) ∂P) atTop
      (𝓝 (∫ ω', G (counts n (η ω')) ∂P')) := by
  have := hη.1
  obtain ⟨G', hG'⟩ := exists_extension_embedNat G hG
  have hemb : Measurable (embedNat (m := 2 * n ^ 2)) := measurable_of_countable _
  have hV : ∀ N, AEMeasurable (fun ω => embedNat (counts n (unfoldedProcess ρ E X N ω))) P :=
    fun N => hemb.comp_aemeasurable
      (aemeasurable_counts_unfoldedProcess ρ E (fun k => (hlaw k).aemeasurable) N n)
  have hW : AEMeasurable (fun ω => embedNat (counts n (η ω))) P' :=
    hemb.comp_aemeasurable ((measurable_counts n).comp_aemeasurable hη.2.1)
  let μN : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (2 * n ^ 2))) := fun N =>
    ⟨P.map fun ω => embedNat (counts n (unfoldedProcess ρ E X N ω)),
      (Measure.isProbabilityMeasure_map_iff (hV N)).2 inferInstance⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin (2 * n ^ 2))) :=
    ⟨P'.map fun ω => embedNat (counts n (η ω)),
      (Measure.isProbabilityMeasure_map_iff hW).2 inferInstance⟩
  have hconv : Tendsto μN atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simp only [μN, μ₀, ProbabilityMeasure.coe_mk]
    rw [charFun_counts_eta hη hn t]
    simp_rw [charFun_counts_unfoldedProcess hind hlaw hn _ t]
    rw [← Complex.exp_sum]
    apply Complex.tendsto_one_add_pow_exp_of_tendsto
    simp_rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hab : cellPoint n j ≤ ((cellOffset n j : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn'.le
    have hp := tendsto_mul_measure_preimage hcont hpos hab
    have hba : ((cellOffset n j : ℝ) + 1) / n - cellPoint n j = 1 / n := by
      rw [cellPoint]
      ring
    rw [hba] at hp
    have hpC := ((Complex.continuous_ofReal.tendsto _).comp hp).mul_const
      (Complex.exp (t j * Complex.I) - 1)
    refine hpC.congr fun N => ?_
    simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_natCast, cell]
    ring
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) G'
  simp only [μN, μ₀, ProbabilityMeasure.coe_mk] at hint
  rw [integral_map hW G'.continuous.aestronglyMeasurable] at hint
  simp_rw [integral_map (hV _) G'.continuous.aestronglyMeasurable, hG'] at hint
  exact hint

private lemma integrable_comp_of_countable {Ω₀ : Type*} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    [IsFiniteMeasure Q] {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {c : Ω₀ → α} (hc : AEMeasurable c Q) (G : α → ℝ) {B : ℝ}
    (hB : ∀ k, |G k| ≤ B) : Integrable (fun ω => G (c ω)) Q :=
  Integrable.of_bound ((measurable_of_countable G).comp_aemeasurable hc).aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB _)

private lemma abs_integral_sub_le_of_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {f g h : Ω₀ → ℝ} (hf : Integrable f Q) (hg : Integrable g Q) (hh : Integrable h Q)
    (hfg : ∀ᵐ ω ∂Q, |f ω - g ω| ≤ h ω) :
    |∫ ω, f ω ∂Q - ∫ ω, g ω ∂Q| ≤ ∫ ω, h ω ∂Q := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs hh hfg)

/-- **Poisson limit of the unfolded spectrum of a decoupled diagonal matrix.** Let
$\rho : \mathbb{R} \to \mathbb{R}$ be a function that is continuous at a point $E$ with
$\rho(E) > 0$. Let $X_0, X_1, X_2, \dots$ be independent real random variables on a probability
space $(\Omega, P)$, each with law the measure $A \mapsto \int_A \max(\rho(x), 0)\,dx$ on
$\mathbb{R}$ (a lower Lebesgue integral when $\rho$ is not measurable). For $N \ge 1$, let
$\Xi_N = \sum_{k=1}^{N} \delta_{N \rho(E) (X_k - E)}$ be the unfolded spectrum of the diagonal
matrix with entries $X_1, \dots, X_N$, and let $\Xi_0 = 0$.

Let $\eta$ be a homogeneous Poisson point process of intensity $1$ on $\mathbb{R}$, defined on a
probability space $(\Omega', P')$: a random measure on $\mathbb{R}$, measurable in the outcome up
to a null set, whose values are almost surely locally finite counting measures (on every bounded
interval, a finite sum of Dirac masses), such that the number of points $\eta(A)$ in every bounded
measurable set $A$ has the Poisson law with mean the Lebesgue measure of $A$, and the numbers of
points in pairwise disjoint bounded measurable sets are independent.

Then $\Xi_N$ converges to $\eta$ in distribution for the vague topology as $N \to \infty$:
$\int F(\Xi_N)\,dP \to \int F(\eta)\,dP'$ for every bounded function $F$ from the measures on
$\mathbb{R}$ to $\mathbb{R}$ whose restriction to the locally finite counting measures is
continuous for the vague topology. In that topology, measures $\mu_i$ converge to $\mu$ when
$\int f\,d\mu_i \to \int f\,d\mu$ for every continuous compactly supported
$f : \mathbb{R} \to \mathbb{R}$. The function $\rho$ need not be measurable or nonnegative.

Source: derived here. This is the convergence clause of the exponential gap density theorem for
decoupled diagonal matrices ($\beta = 0$), without that theorem's hypotheses that $\rho$ is
measurable and nonnegative. -/
public theorem convergesInDistributionVague_unfoldedProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (ρ : ℝ → ℝ) (E : ℝ)
    (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x => ENNReal.ofReal (ρ x)) P)
    (hcont : ContinuousAt ρ E) (hpos : 0 < ρ E)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ)
    (hη : IsUnitPoissonProcess P' η) :
    ConvergesInDistributionVague P (unfoldedProcess ρ E X) P' η := by
  rintro F ⟨C, hC⟩ hF
  have := hη.1
  have hcξ : ∀ N n, AEMeasurable (fun ω => counts n (unfoldedProcess ρ E X N ω)) P :=
    fun N n => aemeasurable_counts_unfoldedProcess ρ E (fun k => (hlaw k).aemeasurable) N n
  have hcη : ∀ n, AEMeasurable (fun ω => counts n (η ω)) P' :=
    fun n => (measurable_counts n).comp_aemeasurable hη.2.1
  have hFξ : ∀ N, Integrable (fun ω => F (unfoldedProcess ρ E X N ω)) P := fun N =>
    Integrable.of_bound (aestronglyMeasurable_comp hF
      (Eventually.of_forall fun ω => isLocallyFiniteCounting_unfoldedProcess ρ E X N ω)
      (hcξ N)) C (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hFη : Integrable (fun ω => F (η ω)) P' :=
    Integrable.of_bound (aestronglyMeasurable_comp hF hη.2.2.1 hcη) C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hosc : ∀ n k, |osc F n k| ≤ 2 * C := fun n k => by
    rw [abs_of_nonneg (osc_nonneg _ _ _)]
    exact osc_le hC n k
  have ha : Tendsto (fun n => ∫ ω, osc F n (counts n (η ω)) ∂P') atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => 2 * C)
      (fun n => ((measurable_of_countable (osc F n)).comp_aemeasurable
        (hcη n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hosc n _)
      (by filter_upwards [hη.2.2.1] with ω hω; exact tendsto_osc hF hω)
    simpa using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn, hna⟩ : ∃ n, 0 < n ∧ ∫ ω, osc F n (counts n (η ω)) ∂P' < ε / 4 := by
    obtain ⟨n, hn⟩ := ((ha.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨n, hn.2, hn.1⟩
  have hb := tendsto_integral_counts hind hlaw hcont hpos hη hn (osc F n) (hosc n)
  have hc := tendsto_integral_counts hind hlaw hcont hpos hη hn
    (fun k => F (discretize n k)) (fun k => hC _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hb.eventually (gt_mem_nhds
    (show ∫ ω, osc F n (counts n (η ω)) ∂P' < ε / 2 by linarith))).and
    (hc.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.dist_eq] at h2
  have hΦξ := integrable_comp_of_countable (hcξ N n) (fun k => F (discretize n k)) (fun k => hC _)
  have hΦη := integrable_comp_of_countable (hcη n) (fun k => F (discretize n k)) (fun k => hC _)
  have hoξ := integrable_comp_of_countable (hcξ N n) (osc F n) (hosc n)
  have hoη := integrable_comp_of_countable (hcη n) (osc F n) (hosc n)
  have e1 := abs_integral_sub_le_of_ae (hFξ N) hΦξ hoξ
    (Eventually.of_forall fun ω => le_osc hC n (isLocallyFiniteCounting_unfoldedProcess ρ E X N ω))
  have e2 := abs_integral_sub_le_of_ae hFη hΦη hoη
    (by filter_upwards [hη.2.2.1] with ω hω; exact le_osc hC n hω)
  rw [Real.dist_eq]
  have e3 := abs_sub_le (∫ ω, F (unfoldedProcess ρ E X N ω) ∂P)
    (∫ ω, F (discretize n (counts n (unfoldedProcess ρ E X N ω))) ∂P) (∫ ω, F (η ω) ∂P')
  have e4 := abs_sub_le (∫ ω, F (discretize n (counts n (unfoldedProcess ρ E X N ω))) ∂P)
    (∫ ω, F (discretize n (counts n (η ω))) ∂P') (∫ ω, F (η ω) ∂P')
  rw [abs_sub_comm (∫ ω, F (discretize n (counts n (η ω))) ∂P')] at e4
  linarith

/-- **Exponential gap density for decoupled diagonal matrices (β = 0).** When all off-diagonal
couplings vanish in an $N \times N$ diagonal matrix $H_0 = \operatorname{diag}(X_1, \dots, X_N)$
with i.i.d. smooth-density entries ($\beta = 0$), the locally unfolded bulk eigenvalues converge
to a unit-intensity Poisson point process whose consecutive spacing density is
$p_{\mathrm{Poi}}(s) = e^{-s}$ with $p_{\mathrm{Poi}}(0) = 1 > 0$.

Let $X_1, X_2, \dots$ be i.i.d. real random variables with common probability density
$\rho : \mathbb{R} \to [0, \infty)$ that is continuous and strictly positive at a bulk energy
$E \in \mathbb{R}$ ($\rho(E) > 0$), and form the $N \times N$ decoupled diagonal matrix
$H_{0,N} := \operatorname{diag}(X_1, \dots, X_N)$, whose eigenvalues are $X_1, \dots, X_N$. Consider
the locally unfolded eigenvalue point process around $E$,
$\Xi_N^{(E)} := \sum_{k=1}^N \delta_{N \rho(E)(X_k - E)}$ (`unfoldedProcess`).

1. **Poisson point process limit:** a homogeneous Poisson point process $\Pi$ on $\mathbb{R}$ of
   intensity $1$ exists (`IsUnitPoissonProcess`), and as $N \to \infty$, $\Xi_N^{(E)}$ converges
   weakly, in the vague topology on locally finite counting measures on $\mathbb{R}$, to every such
   process (`ConvergesInDistributionVague`).
2. **Exponential consecutive spacing density:** for every such process $\Pi$ and every reference
   point $a \in \mathbb{R}$, the spacings between consecutive points of $\Pi$ to the right of $a$,
   the interarrival times after the first of the counting process $t \mapsto \Pi((a, a + t])$
   (`countFrom`, `ProbabilityTheory.PoissonProcess.interarrival`), are i.i.d.
   $\operatorname{Exp}(1)$ (`expMeasure 1`), with normalized gap density
   $p_{\mathrm{Poi}}(s) = e^{-s}$ on $s \ge 0$, the exponential density `gammaPDFReal 1 1`,
   satisfying
   $\int_0^\infty p_{\mathrm{Poi}}(s)\, ds = 1$, $\int_0^\infty s\, p_{\mathrm{Poi}}(s)\, ds = 1$,
   and $p_{\mathrm{Poi}}(0) = 1 > 0$ (derived here: the mean and the value at $0$).

The limiting Poisson gap density is maximal at zero, so there is no level repulsion in this model.

The reference point $a$ makes the statement about consecutive spacings precise: the spacing that
contains $a$ is not among them, as its length is the sum of the two independent
$\operatorname{Exp}(1)$ distances from $a$ to the nearest points on either side. The unfolded sum
uses `X 1` through `X N`; the independence and common-law hypotheses are imposed on the whole family
`X`, including `X 0`.

Source: M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press
(2004), Chapter 1, Section 1.5 and Chapter 16; P. J. Forrester, *Log-Gases and Random Matrices*,
London Mathematical Society Monographs 34, Princeton University Press (2010), Chapter 1,
Section 1.3 and Chapter 8. These locators are the page's own: neither book could be read, so they
are not checked here.

Source of the spacing clause: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS
Textbooks, Cambridge University Press (2017), Theorem 7.2 (interval theorem), for the homogeneous
Poisson process of rate $1$ on $[0, \infty)$ obtained from $\Pi$ by restricting it to
$(a, \infty)$ (Theorem 5.2) and shifting by $-a$ (Theorem 5.1). -/
public theorem decoupledDiagonal_poissonLevelSpacing :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure ℝ),
      IsUnitPoissonProcess P' η) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (ρ : ℝ → ℝ) (E : ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
      iIndepFun X P → (∀ k, HasLaw (X k) (volume.withDensity fun x => ENNReal.ofReal (ρ x)) P) →
      ContinuousAt ρ E → 0 < ρ E →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ),
        IsUnitPoissonProcess P' η →
          ConvergesInDistributionVague P (unfoldedProcess ρ E X) P' η) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ),
      IsUnitPoissonProcess P' η → ∀ a : ℝ,
        iIndepFun (fun k ω => interarrival (countFrom η a) (k + 1) ω) P' ∧
        ∀ k, HasLaw (fun ω => interarrival (countFrom η a) (k + 1) ω) (expMeasure 1) P') ∧
    (∀ s : ℝ, 0 ≤ s → gammaPDFReal 1 1 s = Real.exp (-s)) ∧
    (∫ s in Set.Ici (0 : ℝ), gammaPDFReal 1 1 s) = 1 ∧
    (∫ s in Set.Ici (0 : ℝ), s * gammaPDFReal 1 1 s) = 1 ∧
    gammaPDFReal 1 1 0 = 1 ∧ 0 < gammaPDFReal 1 1 0 := by
  refine ⟨exists_isUnitPoissonProcess, ?_, ?_, gamma_facts⟩
  · -- `convergesInDistributionVague_unfoldedProcess` needs neither `Measurable ρ` nor `0 ≤ ρ`.
    intro Ω _ P _ X ρ E _ _ hind hlaw hcont hpos Ω' _ P' η hη
    exact convergesInDistributionVague_unfoldedProcess P X ρ E hind hlaw hcont hpos P' η hη
  · intro Ω' _ P' η hη a
    exact interarrival_part P' η hη a

end WantedExt.Probability.PoissonLevelSpacingWanted
