/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Order.Interval.Set.Nat

/-!
# Gamma waiting time for passenger mutations along a cell lineage

Follow one cell lineage forward from tumour initiation and measure time in cell divisions along
it. Neutral (passenger) mutations in a sequenced target of `L` base pairs, at a point-mutation
rate `u` per base pair per division, arise along the lineage as a homogeneous Poisson process of
rate `r = u L` per division; mutations present before initiation are neglected. Yachida et al.
(2010, Methods, "Modeling Tumor Evolution") deduce that the number `S_N` of divisions until the
lineage carries `N` passengers is the sum of `N` independent exponential waiting times of mean
`1 / r`, so that it has the Gamma law with shape `N` and scale `1 / r`, mean `N / r` and standard
deviation `√N / r`, and they estimate the elapsed time by `T = (T_gen / r)(N ± √N)`, the mean
plus or minus one standard deviation, for a mean time `T_gen` between divisions. The passengers
present in every sample of a patient were acquired on the lineage of a single cell, the founder
of the parental clone, so that their number dates the founder's birth.

**The model** (`IsPassengerClock`). The waiting times `T 0, T 1, …` between successive passengers
are i.i.d. exponential with rate `r`: the `n`-th passenger arrives after
`PoissonProcess.arrivalTime T n = T 0 + ⋯ + T (n - 1)` divisions, and the passenger count
`PoissonProcess.count T` is a Poisson process of rate `r` (`PoissonProcess.isPoissonProcess_count`,
Kingman 1993, ch. 4). `S_N` (`divisionsUntil T N`) is the infimum of the times at which the count
is `N`; it is almost surely the `N`-th arrival time, whose Gamma law is
`PoissonProcess.hasLaw_arrivalTime`, and the moments are those of the Gamma law
(`integral_id_gammaMeasure`, `variance_id_gammaMeasure`).

**Clonal founding.** Cells are ordered by ancestry, `a ≤ c` when `a` is `c` or an ancestor of
`c`, and the ancestors of each cell form a finite chain, its lineage. Each passenger `m` arises
once, in the cell `origin m`, and is carried by the descendants of that cell (the infinite-sites
assumption); a sample is represented by the cell that founded it. The founder of the passengers
carried by every sample (`sharedPassengers`) is the last cell, on the lineage of any sample, in
which one of them arose (`exists_founder`).

## Main definitions

* `passengerRate u L`: the rate `r = u L`.
* `IsPassengerClock P u L T`: passengers along a lineage, with i.i.d. exponential waiting times.
* `divisionsUntil T N`: the number `S_N` of divisions until the lineage carries `N` passengers.
* `potentialDoublingTime lam Ts LI`: the potential doubling time `T_pot = λ T_s / LI`.
* `sharedPassengers origin samples`: the passengers carried by every sample.

## Main results

* `gamma_waiting_time`: the Poisson count, `S_N` as a sum of exponential waiting times, its Gamma
  law, mean and standard deviation, the elapsed-time estimate, the founder of the parental clone
  and the rate for the source's values.

## References

* S. Yachida, S. Jones, I. Bozic, T. Antal, R. Leary, B. Fu, M. Kamiyama, R. H. Hruban,
  J. R. Eshleman, M. A. Nowak, V. E. Velculescu, K. W. Kinzler, B. Vogelstein,
  C. A. Iacobuzio-Donahue, *Distant metastasis occurs late during the genetic evolution of
  pancreatic cancer*, Nature 467 (2010), 1114–1117, Methods, "Modeling Tumor Evolution".
* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.CancerGenomics.PassengerMutationClock

open ProbabilityTheory.PoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The passenger clock along a lineage -/

-- The rate `r = u L` of passengers per division, for a point-mutation rate `u` per base pair per
-- division and `L` sequenced base pairs.
def passengerRate (u : ℝ≥0) (L : ℕ) : ℝ≥0 :=
  u * L

lemma passengerRate_pos {u : ℝ≥0} {L : ℕ} (hu : 0 < u) (hL : 0 < L) : 0 < passengerRate u L :=
  mul_pos hu (Nat.cast_pos.2 hL)

/-- **Passenger-mutation clock along a cell lineage.** Time is measured in cell divisions along a
lineage followed from tumour initiation, and passengers in a sequenced target of `L` base pairs
arise at a point-mutation rate `u` per base pair per division. Under `P`, the waiting times
`T 0, T 1, …` between successive passengers acquired after initiation, `T 0` being the wait for
the first, are independent and exponential with rate `r = u L` (`passengerRate u L`). This is the
model of Yachida et al. (2010, Methods, "Modeling Tumor Evolution"). -/
structure IsPassengerClock (P : Measure Ω) (u : ℝ≥0) (L : ℕ) (T : ℕ → Ω → ℝ) : Prop where
  /-- Each waiting time is exponential with rate `u L`. -/
  hasLaw_waitingTime : ∀ i, HasLaw (T i) (expMeasure (passengerRate u L)) P
  /-- The waiting times are independent. -/
  iIndepFun_waitingTime : iIndepFun T P

-- The number `S_N` of divisions until the lineage carries exactly `N` passengers acquired after
-- initiation: the least time `s ≥ 0` at which the passenger count `count T s` is `N` (`0` when
-- there is none, which happens only on a null set in the model).
noncomputable def divisionsUntil (T : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf {s : ℝ≥0 | count T s ω = N}

-- The potential doubling time `T_pot = λ T_s / LI` of a population with S-phase duration `T_s`
-- and S-phase labelling index `LI`, where `λ` corrects for the non-uniform age distribution of
-- cells through the cycle.
noncomputable def potentialDoublingTime (lam Ts LI : ℝ) : ℝ :=
  lam * Ts / LI

private lemma strictMono_arrivalTime {T : ℕ → Ω → ℝ} {ω : Ω} (hω : ∀ i, 0 < T i ω) :
    StrictMono fun n ↦ arrivalTime T n ω :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [arrivalTime_succ]
    exact lt_add_of_pos_right _ (hω n)

private lemma arrivalTime_nonneg {T : ℕ → Ω → ℝ} {ω : Ω} (hω : ∀ i, 0 < T i ω) (n : ℕ) :
    0 ≤ arrivalTime T n ω :=
  Finset.sum_nonneg fun i _ ↦ (hω i).le

-- On a path with positive waiting times, the lineage first carries `N` passengers at the `N`-th
-- arrival time.
lemma divisionsUntil_eq_arrivalTime {T : ℕ → Ω → ℝ} {ω : Ω} (hω : ∀ i, 0 < T i ω) (N : ℕ) :
    (divisionsUntil T N ω : ℝ) = arrivalTime T N ω := by
  have hmono := strictMono_arrivalTime hω
  set s₀ : ℝ≥0 := ⟨arrivalTime T N ω, arrivalTime_nonneg hω N⟩ with hs₀
  have hleast : IsLeast {s : ℝ≥0 | count T s ω = N} s₀ := by
    refine ⟨count_of_gap T s₀ ω (fun i ↦ (hω i).le) N ⟨le_rfl, hmono (Nat.lt_succ_self N)⟩,
      fun s hs ↦ ?_⟩
    by_contra hlt
    have hlt' : (s : ℝ) < arrivalTime T N ω := not_le.mp hlt
    have hN : N ≠ 0 := by
      rintro rfl
      simp only [arrivalTime_zero] at hlt'
      exact absurd s.coe_nonneg (not_le.mpr hlt')
    have hsub : {n : ℕ | arrivalTime T (n + 1) ω ≤ s} ⊆ Iio (N - 1) := fun n hn ↦ by
      have h1 : n + 1 < N := hmono.lt_iff_lt.mp (lt_of_le_of_lt hn hlt')
      simp only [mem_Iio]
      omega
    have hcount : count T s ω ≤ N - 1 :=
      (ncard_le_ncard hsub (finite_Iio _)).trans (ncard_Iio_nat _).le
    rw [hs] at hcount
    omega
  rw [divisionsUntil, hleast.csInf_eq]
  rfl

variable {u : ℝ≥0} {L : ℕ} {T : ℕ → Ω → ℝ}

lemma IsPassengerClock.ae_divisionsUntil_eq (h : IsPassengerClock P u L T) (hu : 0 < u)
    (hL : 0 < L) :
    ∀ᵐ ω ∂P, ∀ N, (divisionsUntil T N ω : ℝ) = arrivalTime T N ω := by
  filter_upwards [ae_interarrival_pos (passengerRate_pos hu hL) h.hasLaw_waitingTime] with ω hω N
  exact divisionsUntil_eq_arrivalTime hω N

lemma IsPassengerClock.hasLaw_divisionsUntil (h : IsPassengerClock P u L T) (hu : 0 < u)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun ω ↦ (divisionsUntil T N ω : ℝ)) (gammaMeasure N (passengerRate u L)) P := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hlaw := hasLaw_arrivalTime (passengerRate_pos hu hL) h.hasLaw_waitingTime
    h.iIndepFun_waitingTime n
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  exact hlaw.congr <| (h.ae_divisionsUntil_eq hu hL).mono fun ω hω ↦ hω (n + 1)

lemma IsPassengerClock.integral_divisionsUntil (h : IsPassengerClock P u L T) (hu : 0 < u)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (divisionsUntil T N ω : ℝ) ∂P = N / passengerRate u L := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (0 : ℝ) < passengerRate u L := NNReal.coe_pos.mpr (passengerRate_pos hu hL)
  rw [(h.hasLaw_divisionsUntil hu hL hN).integral_eq, integral_id_gammaMeasure hN' hr]

lemma IsPassengerClock.variance_divisionsUntil (h : IsPassengerClock P u L T) (hu : 0 < u)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    variance (fun ω ↦ (divisionsUntil T N ω : ℝ)) P = N / (passengerRate u L : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (0 : ℝ) < passengerRate u L := NNReal.coe_pos.mpr (passengerRate_pos hu hL)
  rw [(h.hasLaw_divisionsUntil hu hL hN).variance_eq, variance_id_gammaMeasure hN' hr]

-- Converting divisions into time at `T_gen` per division: the elapsed time `T_gen S_N` has mean
-- `(T_gen / r) N` and standard deviation `(T_gen / r) √N`.
lemma IsPassengerClock.elapsedTime_mean_sub_add_sd (h : IsPassengerClock P u L T) (hu : 0 < u)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {Tgen : ℝ} (hT : 0 < Tgen) :
    (∫ ω, Tgen * divisionsUntil T N ω ∂P) -
          √(variance (fun ω ↦ Tgen * divisionsUntil T N ω) P) =
        Tgen / passengerRate u L * (N - √N) ∧
      (∫ ω, Tgen * divisionsUntil T N ω ∂P) +
          √(variance (fun ω ↦ Tgen * divisionsUntil T N ω) P) =
        Tgen / passengerRate u L * (N + √N) := by
  have hr : (0 : ℝ) < passengerRate u L := passengerRate_pos hu hL
  have hmean : ∫ ω, Tgen * divisionsUntil T N ω ∂P = Tgen / passengerRate u L * N := by
    rw [integral_const_mul, h.integral_divisionsUntil hu hL hN]
    ring
  have hsd : √(variance (fun ω ↦ Tgen * divisionsUntil T N ω) P) =
      Tgen / passengerRate u L * √N := by
    rw [variance_const_mul, h.variance_divisionsUntil hu hL hN,
      show Tgen ^ 2 * (N / (passengerRate u L : ℝ) ^ 2) = (Tgen / passengerRate u L) ^ 2 * N by
        field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hT hr).le]
  rw [hmean, hsd]
  constructor <;> ring

/-! ### Clonal founding -/

-- The passengers carried by every cell of `samples`, a passenger `m` being carried by the cells
-- `c` with `origin m ≤ c`.
def sharedPassengers {C M : Type*} [LE C] (origin : M → C) (samples : Set C) : Set M :=
  {m | ∀ c ∈ samples, origin m ≤ c}

-- The founder of the passengers shared by a nonempty set of samples, in a genealogy whose cells
-- have finite chains of ancestors.
lemma exists_founder {C M : Type*} [PartialOrder C] (hchain : ∀ c : C, IsChain (· ≤ ·) (Iic c))
    (hfin : ∀ c : C, (Iic c).Finite) {origin : M → C} {samples : Set C} (hs : samples.Nonempty)
    (hS : (sharedPassengers origin samples).Nonempty) :
    ∃ f : C, (∀ c ∈ samples, f ≤ c) ∧
      (∀ m, origin m ≤ f ↔ m ∈ sharedPassengers origin samples) ∧
      (∀ c, (∀ m ∈ sharedPassengers origin samples, origin m ≤ c) ↔ f ≤ c) ∧
      (∃ m ∈ sharedPassengers origin samples, origin m = f) ∧
      ∀ c ∈ samples, ∀ m, (origin m ≤ c ∧ ¬origin m ≤ f) ↔ (f < origin m ∧ origin m ≤ c) := by
  obtain ⟨c₀, hc₀⟩ := hs
  set S := sharedPassengers origin samples with hS_def
  have hsub : origin '' S ⊆ Iic c₀ := by
    rintro _ ⟨m, hm, rfl⟩
    exact hm c₀ hc₀
  obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hmax⟩ := ((hfin c₀).subset hsub).exists_maximal (hS.image origin)
  have hgreatest : ∀ m ∈ S, origin m ≤ origin m₀ := fun m hm ↦
    ((hchain c₀).total (hsub ⟨m, hm, rfl⟩) (hsub ⟨m₀, hm₀, rfl⟩)).elim id
      fun hle ↦ hmax ⟨m, hm, rfl⟩ hle
  have hbelow : ∀ c ∈ samples, origin m₀ ≤ c := fun c hc ↦ hm₀ c hc
  refine ⟨origin m₀, hbelow, fun m ↦ ⟨fun hm c hc ↦ hm.trans (hbelow c hc), hgreatest m⟩,
    fun c ↦ ⟨fun hc ↦ hc m₀ hm₀, fun hc m hm ↦ (hgreatest m hm).trans hc⟩, ⟨m₀, hm₀, rfl⟩,
    fun c hc m ↦ ⟨fun ⟨hmc, hmf⟩ ↦ ⟨?_, hmc⟩, fun ⟨hfm, hmc⟩ ↦ ⟨hmc, not_le_of_gt hfm⟩⟩⟩
  rcases (hchain c).total (show origin m₀ ∈ Iic c from hbelow c hc)
    (show origin m ∈ Iic c from hmc) with hle | hle
  · exact lt_of_le_of_ne hle fun heq ↦ hmf heq.ge
  · exact absurd hle hmf

/-! ### The source's rate -/

-- `u = 5 × 10⁻¹⁰` and `L = 31.7 × 10⁶` give `r = 0.01585`, which is `0.016` to three decimals.
private lemma passengerRate_source :
    (passengerRate 5e-10 31700000 : ℝ) = 0.01585 ∧
      |(passengerRate 5e-10 31700000 : ℝ) - 0.016| < 0.0005 := by
  have h : (passengerRate 5e-10 31700000 : ℝ) = 0.01585 := by
    simp only [passengerRate, NNReal.coe_mul, NNReal.coe_natCast]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

/-! ### The main theorem -/

/-- **Gamma waiting time for passenger mutations along a cell lineage.**

Measure time in divisions along a cell lineage followed from tumour initiation (Yachida et al.
2010, Methods, "Modeling Tumor Evolution"). Passengers in a sequenced target of `L ≥ 1` base pairs
arise at a point-mutation rate `u > 0` per base pair per division, and the waiting times
`T 0, T 1, …` between successive passengers acquired after initiation, `T 0` being the wait for
the first, are independent and exponential with rate `r = u L` (`IsPassengerClock`). Then:

* the passenger count `count T s`, the number of `n ≥ 1` with `T 0 + ⋯ + T (n - 1) ≤ s` (`0` if
  there are infinitely many), is a homogeneous Poisson process of rate `r` (`IsPoissonProcess`);
* for every `N ≥ 1`, the number `S_N` of divisions until the lineage carries exactly `N`
  passengers (`divisionsUntil T N`, the infimum of the times `s ≥ 0` with `count T s = N`) is
  almost surely `T 0 + ⋯ + T (N - 1)`, the sum of `N` of the independent exponential waiting
  times, each of which has mean `1 / r`;
* `S_N` has the Gamma law with shape `N` and scale `1 / r` (`gammaMeasure N r`, of rate `r`);
* `E[S_N] = N / r` and `sd(S_N) = √Var(S_N) = √N / r`;
* for every mean time `T_gen > 0` between successive divisions, the elapsed time `T_gen S_N` has
  mean minus one standard deviation `(T_gen / r)(N - √N)` and mean plus one standard deviation
  `(T_gen / r)(N + √N)`: this is the estimate `T = (T_gen / r)(N ± √N)`. In particular this holds
  for `T_gen = T_pot = λ T_s / LI` (`potentialDoublingTime`), the potential doubling time of a
  population with S-phase duration `T_s > 0` and S-phase labelling index `LI > 0`, where the
  factor `λ > 0` corrects for the non-uniform age distribution of cells through the cycle.

For clonal founding, let the cells form a genealogy: a partial order `≤`, where `a ≤ c` when `a`
is `c` or an ancestor of `c`, in which the ancestors of each cell form a finite chain. Each
passenger `m` arose in the cell `origin m` and is carried by the cells `c` with `origin m ≤ c`.
Let `samples` be a nonempty set of cells, each the founder of a sampled clone, and suppose some
passenger is carried by every sampled cell; call these passengers shared
(`sharedPassengers origin samples`; their number is `N₁`). Then there is a cell `f`, the founder
of the parental clone, such that:

* `f` is `c` or an ancestor of `c` for every sampled cell `c`;
* the passengers carried by `f` are exactly the shared ones;
* the cells carrying every shared passenger are `f` and its descendants; in particular each
  proper ancestor of `f` lacks one of them;
* one of the shared passengers arose in `f`;
* for every sampled cell `c`, the passengers carried by `c` but not by `f`, those present in the
  clone of `c` but not in the parental clone (their number is `N₂`), are those that arose in a
  cell `a` with `f < a ≤ c`, on the lineage of `c` after `f`.

Finally, `u = 5 × 10⁻¹⁰` and `L = 31.7 × 10⁶` give `r = 0.01585`, and `|r - 0.016| < 0.0005`,
so `r ≈ 0.016` to three decimal places. -/
theorem gamma_waiting_time (hu : 0 < u) (hL : 0 < L) (h : IsPassengerClock P u L T)
    {C M : Type*} [PartialOrder C] (hchain : ∀ c : C, IsChain (· ≤ ·) (Iic c))
    (hfin : ∀ c : C, (Iic c).Finite) :
    IsPoissonProcess (count T) (passengerRate u L) P ∧
    (∀ N : ℕ, 1 ≤ N →
      (∀ᵐ ω ∂P, (divisionsUntil T N ω : ℝ) = ∑ i ∈ Finset.range N, T i ω) ∧
      (∀ i, ∫ ω, T i ω ∂P = 1 / passengerRate u L) ∧
      HasLaw (fun ω ↦ (divisionsUntil T N ω : ℝ)) (gammaMeasure N (passengerRate u L)) P ∧
      ∫ ω, (divisionsUntil T N ω : ℝ) ∂P = N / passengerRate u L ∧
      √(variance (fun ω ↦ (divisionsUntil T N ω : ℝ)) P) = √N / passengerRate u L ∧
      (∀ Tgen : ℝ, 0 < Tgen →
        (∫ ω, Tgen * divisionsUntil T N ω ∂P) -
            √(variance (fun ω ↦ Tgen * divisionsUntil T N ω) P) =
          Tgen / passengerRate u L * (N - √N) ∧
        (∫ ω, Tgen * divisionsUntil T N ω ∂P) +
            √(variance (fun ω ↦ Tgen * divisionsUntil T N ω) P) =
          Tgen / passengerRate u L * (N + √N)) ∧
      ∀ lam Ts LI : ℝ, 0 < lam → 0 < Ts → 0 < LI →
        (∫ ω, potentialDoublingTime lam Ts LI * divisionsUntil T N ω ∂P) -
            √(variance (fun ω ↦ potentialDoublingTime lam Ts LI * divisionsUntil T N ω) P) =
          potentialDoublingTime lam Ts LI / passengerRate u L * (N - √N) ∧
        (∫ ω, potentialDoublingTime lam Ts LI * divisionsUntil T N ω ∂P) +
            √(variance (fun ω ↦ potentialDoublingTime lam Ts LI * divisionsUntil T N ω) P) =
          potentialDoublingTime lam Ts LI / passengerRate u L * (N + √N)) ∧
    (∀ (origin : M → C) (samples : Set C), samples.Nonempty →
      (sharedPassengers origin samples).Nonempty →
      ∃ f : C, (∀ c ∈ samples, f ≤ c) ∧
        (∀ m, origin m ≤ f ↔ m ∈ sharedPassengers origin samples) ∧
        (∀ c, (∀ m ∈ sharedPassengers origin samples, origin m ≤ c) ↔ f ≤ c) ∧
        (∃ m ∈ sharedPassengers origin samples, origin m = f) ∧
        ∀ c ∈ samples, ∀ m, (origin m ≤ c ∧ ¬origin m ≤ f) ↔ (f < origin m ∧ origin m ≤ c)) ∧
    (passengerRate 5e-10 31700000 : ℝ) = 0.01585 ∧
      |(passengerRate 5e-10 31700000 : ℝ) - 0.016| < 0.0005 := by
  have hr : (0 : ℝ) < passengerRate u L := NNReal.coe_pos.mpr (passengerRate_pos hu hL)
  refine ⟨isPoissonProcess_count (passengerRate_pos hu hL) h.hasLaw_waitingTime
      h.iIndepFun_waitingTime, fun N hN ↦ ⟨?_, fun i ↦ ?_, h.hasLaw_divisionsUntil hu hL hN,
      h.integral_divisionsUntil hu hL hN, ?_, fun Tgen hT ↦
        h.elapsedTime_mean_sub_add_sd hu hL hN hT, fun lam Ts LI hlam hTs hLI ↦
        h.elapsedTime_mean_sub_add_sd hu hL hN (div_pos (mul_pos hlam hTs) hLI)⟩,
    fun origin samples hs hS ↦ exists_founder hchain hfin hs hS, passengerRate_source⟩
  · exact (h.ae_divisionsUntil_eq hu hL).mono fun ω hω ↦ hω N
  · rw [(h.hasLaw_waitingTime i).integral_eq, integral_id_expMeasure hr, one_div]
  · rw [h.variance_divisionsUntil hu hL hN, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq hr.le]

end Domains.Biology.CancerGenomics.PassengerMutationClock
