/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.HopcroftWork

/-!
# Hopcroft's total-work bound

The initialized splitter trace charges one visit for each predecessor of a popped splitter
and one unit per pop. The stronger complete-trace bound in `HopcroftWork` gives the
stated uniform bound with constant `2`. Neither bound measures initialization or the
scans performed by the `List`/`Finset` implementation.
-/

set_option autoImplicit false

namespace Cslib.HopcroftCostWanted

/-- **Hopcroft's total-work bound.**
There is a natural number $C$ such that, for every deterministic finite automaton $M$ with a finite
input alphabet $\Sigma$, listed in a fixed order, a finite state set $Q$ with decidable equality and
$n = |Q|$, and a decidable accepting set, the predecessor cost of the splitter trace of Hopcroft's
loop with fuel $|\Sigma|(n + 1)$ from the initial partition and the initial waiting list is at most

$$C\,|\Sigma|\,(n + 1)\,(\lfloor \log_2 (n + 1) \rfloor + 1).$$

The constant $C$ is absolute: it depends neither on $M$ nor on $\Sigma$. The predecessor-work bound
for the complete Hopcroft run gives this statement with $C = 2$.

Sources:
- J. E. Hopcroft, "An $n \log n$ algorithm for minimizing states in a finite automaton", in *Theory
  of Machines and Computations*, Academic Press, 1971, 189–196.
- J. Berstel, L. Boasson, O. Carton and I. Fagnot, "Minimization of automata", 2010, arXiv:1010.5318
  (the counting argument). -/
public theorem hopcroft_total_work :
  ∃ C : ℕ, ∀ (α σ : Type) [Fintype α] [FinEnum α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)],
    DFA.Hopcroft.hopcroftCost M (DFA.Hopcroft.hopcroftSplitters M
      (Fintype.card α * (Fintype.card σ + 1)) (DFA.Hopcroft.initP M)
      (DFA.Hopcroft.initW M)) ≤
      C * Fintype.card α * (Fintype.card σ + 1) *
        (Nat.log 2 (Fintype.card σ + 1) + 1) := by
  refine ⟨2, ?_⟩
  intro α σ _ _ _ _ M _
  have hn : Fintype.card σ ≤ Fintype.card σ + 1 := Nat.le_succ _
  have hlog : Nat.log 2 (Fintype.card σ) ≤ Nat.log 2 (Fintype.card σ + 1) :=
    Nat.log_mono_right hn
  exact (DFA.Hopcroft.hopcroftCost_complete_le M).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (Nat.add_le_add_right hlog 1))

end Cslib.HopcroftCostWanted
