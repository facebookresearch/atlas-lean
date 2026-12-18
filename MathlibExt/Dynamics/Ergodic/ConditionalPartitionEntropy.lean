/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

/-!
# Conditional entropy of partitions and the partition by an event

Two notions used for the Pinsker factor of a measure-preserving system. The partition of a space
by an event `B` has the two atoms `B` and its complement. The conditional entropy of a finite
partition `ξ` given another, `η`, averages over the atoms of `η` the entropy of the conditional
measures that `ξ` induces on them.

## Main definitions

- `MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy.partitionByEvent`: the partition of a space
  by an event and its complement, indexed by `Bool`.
- `MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy.condPartitionEntropy`: the conditional
  entropy `H_μ(ξ | η)` of a finite partition given another.

## Main results

- `isMeasurablePartition_partitionByEvent`: the partition by a measurable event is a finite
  measurable partition.
- `condPartitionEntropy_nonneg`: the conditional entropy is nonnegative.
- `condPartitionEntropy_univ`: conditioning on the trivial partition gives the entropy of the
  partition.

## Implementation notes

Partitions are families of sets indexed by a finite type, as for `IsMeasurablePartition`, so an
atom may be empty. The partition by `B` is indexed by `Bool`; when `B` is empty or the whole space,
its only nonempty atom is the whole space. The conditional entropy takes measures as real numbers
(`ENNReal.toReal`), and a term whose conditioning atom has measure zero is zero, because division
by zero gives zero in `ℝ`. It is defined for any measure and any two families of sets; for a
probability measure and finite measurable partitions it is the conditional entropy of the source.

## References

- [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
  différentiables* (§5.1, pp. 117, 121–122; exercise E.39, p. 140)][paulin2026introduction]
- [M. Hochman, *Notes on Ergodic Theory* (§11.4, p. 99)][hochman2017ergodic]
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Partition of a space by an event and its complement.** For a set $B$ of a measurable space
$X$, the partition of $X$ by $B$ is the family indexed by $\{\mathrm{true}, \mathrm{false}\}$
whose atoms are $B$ and its complement $X \setminus B$. When $B = \emptyset$ or $B = X$, one atom
is empty and the other is $X$, so the only nonempty atom is $X$: up to an empty atom, which
the partitions of `IsMeasurablePartition` allow, this is the trivial partition $\{X\}$.

Source: introduced here for any set $B$, after the partition $\{B, X \setminus B\}$ of
[F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
différentiables* (exercise E.39, p. 140)][paulin2026introduction], which takes $B$ measurable and
reads the partition as the trivial partition $\{X\}$ when $B = \emptyset$ or $B = X$, and the
partition $P_A = \{A, X \setminus A\}$ of [M. Hochman, *Notes on Ergodic Theory* (§11.4,
p. 99)][hochman2017ergodic]. -/
def partitionByEvent (B : Set α) : Bool → Set α :=
  fun b => if b then B else Bᶜ

/-- **The partition by an event is a finite measurable partition.** For a measurable set $B$ and
any measure $\mu$, the family with atoms $B$ and $X \setminus B$ is a measurable partition: both
atoms are measurable, they are disjoint, and they cover $X$.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (§5.1, p. 117; exercise E.39, p. 140)][paulin2026introduction]. -/
theorem isMeasurablePartition_partitionByEvent (μ : Measure α) {B : Set α}
    (hB : MeasurableSet B) : IsMeasurablePartition μ (partitionByEvent B) where
  measurableSet b := by
    cases b
    · exact hB.compl
    · exact hB
  aedisjoint := by
    intro i j hij
    apply Disjoint.aedisjoint
    cases i <;> cases j
    · exact absurd rfl hij
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact absurd rfl hij
  measure_compl_iUnion := by
    have h : (⋃ b, partitionByEvent B b) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      rw [Set.mem_iUnion]
      by_cases hx : x ∈ B
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
    rw [h, Set.compl_univ, measure_empty]

/-- **Conditional entropy of a finite partition given another.** For a measure $\mu$ and families
$\xi = (A_i)_{i \in I}$ and $\eta = (B_j)_{j \in J}$ of sets indexed by finite types, the
conditional entropy of $\xi$ given $\eta$ is
$$H_\mu(\xi \mid \eta) = \sum_{i, j} \varphi\big(\mu(A_i \cap B_j) / \mu(B_j)\big)\, \mu(B_j),$$
where $\varphi(t) = -t \ln t$ with $\varphi(0) = 0$, the measures are read as real numbers (an
infinite measure as $0$), and a term with $\mu(B_j) = 0$ is $0$.

Source: introduced here for any measure and any two families of sets indexed by finite types,
after the relative entropy $H_\mu(\alpha \mid \beta)$ of [F. Paulin, *Introduction à la théorie
ergodique et aux systèmes dynamiques topologiques et différentiables* (§5.1, p. 121, with
footnote 128)][paulin2026introduction], which is defined there for finite measurable partitions of a
probability space and, as its footnote 128 says, is also called the conditional entropy. -/
noncomputable def condPartitionEntropy (μ : Measure α) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ξ : ι → Set α) (η : κ → Set α) : ℝ :=
  ∑ i, ∑ j, Real.negMulLog ((μ (ξ i ∩ η j)).toReal / (μ (η j)).toReal) * (μ (η j)).toReal

/-- **Conditional entropy is nonnegative.** For any measure $\mu$ and families $\xi$ and $\eta$
of sets indexed by finite types, $H_\mu(\xi \mid \eta) \ge 0$.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (§5.1, p. 122)][paulin2026introduction], which states it for finite measurable
partitions of a probability space; the form for any measure and any families is derived here. -/
theorem condPartitionEntropy_nonneg (μ : Measure α) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ξ : ι → Set α) (η : κ → Set α) : 0 ≤ condPartitionEntropy μ ξ η := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine mul_nonneg (Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) ?_) ENNReal.toReal_nonneg
  by_cases htop : μ (η j) = ⊤
  · simp [htop]
  rcases eq_or_ne (μ (η j)).toReal 0 with h0 | h0
  · simp [h0]
  rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
  exact ENNReal.toReal_mono htop (measure_mono Set.inter_subset_right)

/-- **Conditioning on the trivial partition gives the entropy.** For a probability measure $\mu$
and a family $\xi$ of sets indexed by a finite type, the conditional entropy of $\xi$ given the
trivial partition $\{X\}$ is the entropy of $\xi$: $H_\mu(\xi \mid \{X\}) = H_\mu(\xi)$.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (§5.1, p. 122)][paulin2026introduction], which states it for finite measurable
partitions; the form for any family of sets is derived here. -/
theorem condPartitionEntropy_univ (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] (ξ : ι → Set α) :
    condPartitionEntropy μ ξ (fun _ : Unit => Set.univ) = partitionEntropy μ ξ := by
  simp [condPartitionEntropy, partitionEntropy]

end MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
