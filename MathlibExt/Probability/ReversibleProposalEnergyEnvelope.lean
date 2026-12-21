/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal reversible movement under proposal caps

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §2.4.4, Markov chain Monte
Carlo, p. 40. Vadhan discusses walk matrices and MCMC sampling. For nonnegative reversible flows
with the given row masses, the energy domination combines Peskun's off-diagonal ordering, as in
L. Tierney, *A note on Metropolis–Hastings kernels for general state spaces*, Ann. Appl. Probab. 8
(1998), 1–9, §3 (Lemma 3, p. 5), with the maximality of the Metropolis–Hastings acceptance
probability among reversible kernels with a given proposal (same section, p. 7, attributed there to
Peskun). The equality conditions and the extension to arbitrary competing tables are proved here;
whether earlier sources state them has not been checked. This is not a claim of fastest
total-variation mixing.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversibleProposalEnergyEnvelope
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Maximal symmetric proposal flow with holding.** For a finite directed table $C$,
keep the smaller of the two proposed flows between distinct states. On the diagonal add
all of that row's unused capacity, so its original row total is preserved. If $C_{ij}$ is
a target mass times a proposal probability this describes the flow rather than a transition
row normalized at a possibly null state.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §2.4.4, Markov chain Monte
Carlo, p. 40. Vadhan discusses local Markov moves for sampling. With $C_{ij}=\pi_iQ_{ij}$ this is
the flow $\pi_iP_{ij}$ of the Metropolis–Hastings kernel $P$ with proposal $Q$, whose acceptance
probability is in L. Tierney, *A note on Metropolis–Hastings kernels for general state spaces*, Ann.
Appl. Probab. 8 (1998), 1–9, §3, p. 7. -/
noncomputable def envelope (C : I → I → ℝ) (i j : I) :=
  min (C i j) (C j i)+(if i=j then ∑ k,(C i k-min (C i k) (C k i)) else 0)

/-- **Dirichlet energy in flow units.** Sum squared differences across directed moves,
weighted by their flow, counting both orientations. This is twice the usual normalized
Dirichlet form for a stationary probability flow. Self-loops do not contribute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §2.4.4, Markov chain Monte Carlo, p. 40. The source
analyzes walk matrices by quadratic expressions. Here energies compare alternative accepted
movements at fixed capacities. -/
noncomputable def energy (F : I → I → ℝ) (g : I → ℝ) := ∑ i,∑ j,F i j*(g i-g j)^2

/-- **Simultaneous energy optimum and saturation.** For nonnegative finite proposals,
the envelope is nonnegative, symmetric and has the same row and column totals as the
original row masses. Every symmetric alternative obeying the off-diagonal caps has at
most the envelope's energy on each score. Equality on a given score requires saturating
the smaller directional capacity on every edge whose endpoints have different scores,
and that condition suffices. To interpret a competing table as a walk one additionally
requires nonnegative weights and the same row masses; neither is needed for the inequality.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §2.4.4, Markov chain Monte
Carlo, p. 40. The textbook motivates Markov chain sampling. For nonnegative reversible flows with
the given row masses, the inequality combines Peskun's off-diagonal ordering, as in L. Tierney, *A
note on Metropolis–Hastings kernels for general state spaces*, Ann. Appl. Probab. 8 (1998), 1–9, §3
(Lemma 3, p. 5), with the maximality of the Metropolis–Hastings acceptance probability among
reversible kernels with a given proposal (same section, p. 7, attributed there to Peskun). The
equality characterization, and the inequality for competing tables that need not be nonnegative or
have the given row masses, are proved here; whether earlier sources state them has not been checked.
This is not a mixing-time conclusion. -/
theorem maximal (C : I → I → ℝ) (pos : ∀ i j, 0 ≤ C i j) :
    let F := envelope C
    (∀ i j,0 ≤ F i j ∧ F i j=F j i) ∧ (∀ i,(∑ j,F j i)=∑ j,C i j) ∧
      ∀ (A : I → I → ℝ), (∀ i j,A i j=A j i) → (∀ i j,i ≠ j → A i j ≤ C i j) →
      ∀ g,energy A g ≤ energy F g ∧
        (energy A g=energy F g ↔ ∀ i j,g i ≠ g j → A i j=min (C i j) (C j i)) := by
  intro F
  have sym i j : F i j=F j i := by
    by_cases h : i=j
    · rw [h]
    · simp only [F,envelope,ite_eq_right h,ite_eq_right (Ne.symm h),add_zero,min_comm]
  refine ⟨fun i j ↦ ⟨?_,sym i j⟩,?_,?_⟩
  · dsimp [F,envelope]; apply add_nonneg (le_min (pos i j) (pos j i)); split_ifs
    · exact sum_nonneg (fun k _ ↦ sub_nonneg.mpr (min_le_left ..))
    · rfl
  · intro i; simp_rw [fun j ↦ sym j i]; dsimp [F,envelope]
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),sum_sub_distrib]; ring
  · intro A rev cap g
    let d := fun i j ↦ (F i j-A i j)*(g i-g j)^2
    have bound i j (ne : i ≠ j) : A i j ≤ F i j := by
      simp only [F,envelope,ite_eq_right ne,add_zero]
      exact le_min (cap i j ne) ((rev i j).trans_le (cap j i ne.symm))
    have nn i j : 0 ≤ d i j := by
      by_cases e : i=j
      · simp [e,d]
      · exact mul_nonneg (sub_nonneg.mpr (bound i j e)) (sq_nonneg _)
    have gap : energy F g-energy A g=∑ i,∑ j,d i j := by
      dsimp [energy,d]; simp_rw [sub_mul,sum_sub_distrib]
    refine ⟨sub_nonneg.mp (gap ▸ sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))),⟨?_,?_⟩⟩
    · intro eq i j ne; rw [← eq,sub_self] at gap
      have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))).mp
        gap.symm i (mem_univ _)
      have zero := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp row j (mem_univ _)
      have diff := (mul_eq_zero.mp zero).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr ne))
      have ij : i ≠ j := fun e ↦ ne (congrArg g e)
      simpa [F,envelope,ij] using (sub_eq_zero.mp diff).symm
    · intro eq; apply Eq.symm; apply sub_eq_zero.mp; rw [gap]; apply sum_eq_zero; intro i _
      apply sum_eq_zero; intro j _; by_cases e : g i=g j
      · simp [d,e]
      · simp [d,eq i j e,F,envelope,show i ≠ j from fun h ↦ e (congrArg g h)]

end MathlibExt.Probability.ReversibleProposalEnergyEnvelope
