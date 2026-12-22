/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CommunityInvasion.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Path outcomes for subcommunity classification -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

@[expose] public section

namespace Domains.Biology.Ecology.CommunityInvasion

variable {n k : ℕ} {T : Type*} [Preorder T] {Ω : Type*} [MeasurableSpace Ω]

/-- A point of the target set must be reachable in the neighborhood sense from each full
community start. The target point may depend on the start, and the time may depend on the
neighborhood. The target set itself need not be reached at a finite time.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.1 and §3 accessibility definitions](https://arxiv.org/abs/2007.09025v2). -/
def AccessibleAttractor (attracting : Finset (Fin n) → Prop)
    (P : State n k → Measure Ω) (path : Ω → T → State n k) : Prop :=
  ∀ z ∈ (face Finset.univ : Set (State n k)),
    ∃ I, attracting I ∧ ∃ y ∈ (face I : Set (State n k)),
      ∀ U ∈ 𝓝 y, ∃ t : T, 0 < P z {ω | path ω t ∈ U}

/-- The set of all subsequential weak limits of a path's empirical probability laws at times
escaping to infinity. Convergence of the full sequence or path of laws is not required.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2 and §3, definition of U(ω)](https://arxiv.org/abs/2007.09025v2). -/
def occupationLimits (occupation : T → ProbabilityMeasure (State n k)) :
    Set (ProbabilityMeasure (State n k)) :=
  {μ | ∃ ts : ℕ → T, Tendsto ts atTop atTop ∧ Tendsto (occupation ∘ ts) atTop (𝓝 μ)}

/-- The normalized log densities of every outsider have limsup at most `−α`. This implies
exponential decay without asking the normalized logarithm to converge.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorems 2.5 and 3.4 and proof of B.1](https://arxiv.org/abs/2007.09025v2).

The limsup formulation makes explicit the exponential upper bound in the discrete proof.
The definition does not assert that any model satisfies this bound. -/
def ExponentialOutsiders (I : Finset (Fin n)) (α : ℝ) (rate : T → Fin n → ℝ) : Prop :=
  ∀ i ∉ I, Filter.limsup (fun t => (rate t i : EReal)) atTop ≤ ((-α : ℝ) : EReal)

/-- The near-face exponential-extinction conclusion, uniform for starts sufficiently close to
a compact subset of the relative interior. The neighborhood condition is vacuous for an empty
compact set.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorems 2.5, 3.4, and B.1](https://arxiv.org/abs/2007.09025v2).

The parameter `α` denotes a positive decay exponent, not a required ordinary limit. -/
def LocalExtinction (I : Finset (Fin n))
    (P : State n k → Measure Ω) (rate : Ω → T → Fin n → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ K : Set (State n k), IsCompact K → K ⊆ face I →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ (face Finset.univ : Set (State n k)), (∃ y ∈ K, dist z y < δ) →
        1 - η ≤ (P z {ω | ExponentialOutsiders I α (rate ω)}).toReal

/-- A path is assigned to `I` when its occupation cluster set is nonempty and all its members
are invariant laws with exactly these residents. Along each subsequence converging in
occupation to `μ`, the outsider log rates are the rates of the same `μ`.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorems 2.6 and 3.5, and (B.3)](https://arxiv.org/abs/2007.09025v2).

The subsequential rate assertion uses the averaged-growth identity along occupation limits;
it does not identify different occupation limits or require their rates to agree. -/
def Assigned (invariant : ProbabilityMeasure (State n k) → Prop)
    (r : ProbabilityMeasure (State n k) → Fin n → ℝ) (I : Finset (Fin n))
    (occupation : T → ProbabilityMeasure (State n k)) (rate : T → Fin n → ℝ) : Prop :=
  (occupationLimits occupation).Nonempty ∧
    (∀ μ ∈ occupationLimits occupation, InvariantOn invariant (face I) μ) ∧
    ∀ (ts : ℕ → T) μ, Tendsto ts atTop atTop → Tendsto (occupation ∘ ts) atTop (𝓝 μ) →
      ∀ i ∉ I, Tendsto (fun j => rate (ts j) i) atTop (𝓝 (r μ i))

/-- A nonempty occupation cluster set cannot assign the same path to two distinct faces.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, probability outcomes in Theorems 2.6 and 3.5](https://arxiv.org/abs/2007.09025v2).

Uniqueness is derived here from disjointness of the relative interiors. -/
theorem assigned_unique {invariant : ProbabilityMeasure (State n k) → Prop}
    {r : ProbabilityMeasure (State n k) → Fin n → ℝ} {I J : Finset (Fin n)}
    {occupation : T → ProbabilityMeasure (State n k)} {rate : T → Fin n → ℝ}
    (hI : Assigned invariant r I occupation rate) (hJ : Assigned invariant r J occupation rate) :
    I = J := by
  by_contra hne
  obtain ⟨μ, hμ⟩ := hI.1
  have hmi := (hI.2.1 μ hμ).2
  have hmj := (hJ.2.1 μ hμ).2
  have hz : (μ : Measure (State n k)) (face J)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_face J)).mpr hmj
  have hs : (face I : Set (State n k)) ⊆ (face J)ᶜ := fun _ hx hy =>
    Set.disjoint_left.mp (face_disjoint hne) hx hy
  have hle := measure_mono (μ := (μ : Measure (State n k))) hs
  rw [hmi, hz] at hle
  exact (not_le_of_gt zero_lt_one) hle

/-- On a path for which every sequence of late occupation measures has a convergent
subsequence, agreement of all occupation-limit rates restores an ordinary outsider rate
limit. A unique occupation limit is sufficient, but not necessary, for this agreement.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorems 2.7 and 3.6](https://arxiv.org/abs/2007.09025v2).

The subsequence argument is derived here using the explicitly stated compactness property. -/
theorem tendsto_outsider_of_agreement [IsDirectedOrder T]
    {invariant : ProbabilityMeasure (State n k) → Prop}
    {r : ProbabilityMeasure (State n k) → Fin n → ℝ} {I : Finset (Fin n)}
    {occupation : T → ProbabilityMeasure (State n k)} {rate : T → Fin n → ℝ}
    (b : ℕ → T) (hb : Tendsto b atTop atTop)
    (hcompact : ∀ ts : ℕ → T, Tendsto ts atTop atTop →
      ∃ (subseq : ℕ → ℕ) (μ : ProbabilityMeasure (State n k)), StrictMono subseq ∧
        Tendsto (occupation ∘ (ts ∘ subseq)) atTop (𝓝 μ))
    (hA : Assigned invariant r I occupation rate) {i : Fin n} (hi : i ∉ I) {ℓ : ℝ}
    (hagree : ∀ μ ∈ occupationLimits occupation, r μ i = ℓ) :
    Tendsto (fun t => rate t i) atTop (𝓝 ℓ) := by
  let : Nonempty T := ⟨b 0⟩
  rw [Filter.tendsto_def]
  intro U hU
  by_contra hbad
  change ¬ (∀ᶠ t in atTop, rate t i ∈ U) at hbad
  have hfreq : ∃ᶠ t in atTop, rate t i ∉ U := by
    simpa only [Filter.Frequently, not_not] using hbad
  choose ts hle hout using fun j => (Filter.frequently_atTop.mp hfreq) (b j)
  have ht : Tendsto ts atTop atTop :=
    tendsto_atTop.2 fun t => (hb.eventually_ge_atTop t).mono fun j hj => hj.trans (hle j)
  obtain ⟨subseq, μ, hs, hoc⟩ := hcompact ts ht
  have htime := ht.comp hs.tendsto_atTop
  have hμ : μ ∈ occupationLimits occupation := ⟨ts ∘ subseq, htime, hoc⟩
  have hr := hA.2.2 _ _ htime hoc i hi
  rw [hagree μ hμ] at hr
  obtain ⟨j, hj⟩ := (hr.eventually_mem hU).exists
  exact hout (subseq j) hj

/-- Total probability of the attracting-community outcomes for each interior start. The sum
runs over actual species subsets, not over invariant laws within a face.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, probability sums in Theorems 2.6 and 3.5](https://arxiv.org/abs/2007.09025v2).

Events use the occupation-subsequence interpretation of the rates. -/
noncomputable def Classification (invariant ergodic : ProbabilityMeasure (State n k) → Prop)
    (r : ProbabilityMeasure (State n k) → Fin n → ℝ) (P : State n k → Measure Ω)
    (occupation : Ω → T → ProbabilityMeasure (State n k)) (rate : Ω → T → Fin n → ℝ) : Prop := by
  classical
  exact ∀ z ∈ (face Finset.univ : Set (State n k)),
    (∑ I : Finset (Fin n), if Attracting invariant ergodic r I then
      P z {ω | Assigned invariant r I (occupation ω) (rate ω)} else 0) = 1

end Domains.Biology.Ecology.CommunityInvasion
