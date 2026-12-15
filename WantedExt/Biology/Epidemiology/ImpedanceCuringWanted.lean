/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImpedanceCuring
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime

/-!
# Curing an SIS epidemic under a polylogarithmic budget

Under a curing budget exceeding the cutwidth of the contact network by a polylogarithmic
factor, the modified CURE policy of the source's proof of Theorem 1 stays within that budget
and drives the epidemic to extinction in expected time `O(n log² n / r)`, given a crusade whose
width meets the approximation guarantee
(`modifiedCure_lintegral_extinctionTime_le`). The policy itself is `modifiedCure`, defined from
an ordering selector: it takes no measure until the cut of the infected set falls below a
threshold, then walks that selector's crusade of the bag reached, one bag per segment.

The source's Theorem 1 asserts a polynomial-time curing algorithm. The running time, and the
existence of a polynomial-time selector meeting the width hypothesis, are not formalized here;
the selector and its guarantee are hypotheses of the statement.

The source's policy depends on the history, not on the current infected set alone: it computes a
crusade at the start of a segment and keeps that segment's target until the target is reached,
and it runs waiting periods during which no measure is taken. A controller with memory carries
exactly that information. `CuringController` is such a controller: a finite memory, a curing
rate for each node in each pair of an infected set and a memory, and the memory's new value
after an infection and after a cure. The controlled process is then the continuous-time Markov
chain on those pairs whose rate matrix `curingRateMatrix` this module defines, and the expected
extinction time is the mean hitting time of the pairs with an empty infected set,
`ProbabilityTheory.ctmcHittingTime` integrated against `ctmcInputMeasure`.

The vocabulary of networks, cuts, crusades, impedance and fair impedance is
`Domains.Biology.Epidemiology.ImpedanceCuring` and
`MathlibExt.Combinatorics.Graph.Impedance`, and the polylogarithmic approximation of the
impedance is `MathlibExt.Combinatorics.Graph.Impedance.width_order_le_log_sq`.

## References

* Yuhao Yi, Liren Shan, Shijie Wang, Philip E. Paré and Karl H. Johansson, *Dynamic Curing and
  Network Design in SIS Epidemic Processes*, arXiv:2211.06028v2: §2.2, p. 5, for the process and
  the budget; §3.1, p. 6, for the CURE policy; Lemma 2 and its proof, p. 9, for the target bag
  and the segment's ending condition; Theorem 1, p. 8, and its proof, p. 10, for the modified
  curing policy and its expected extinction time.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ImpedanceCuringWanted

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Combinatorics.Graph.Impedance
open Domains.Biology.Epidemiology.ImpedanceCuring

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **A curing controller with memory.** A finite memory `M`, a curing rate `rate (S, m) v` for
each node `v` in each state, and the memory's new value after an infection (`onInfect`) and
after a cure (`onCure`). A controller of this shape carries the information the source's policy
uses: its memory can hold the current segment's target bag and whether a waiting period is
running, both of which the source updates at the events of the process. A policy depending only
on the current infected set is the case `M = Unit`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §3.1, p. 6, whose policy
computes a crusade at the start of a segment, keeps that segment's target fixed, and runs
waiting periods; the proof of Theorem 1, p. 10, ends a waiting period when the cut of the
infected set falls below a threshold. Carrying that information in a finite memory is derived
here; the source's own memory is finite, being a target bag and a flag. -/
structure CuringController (V : Type u) (M : Type u) where
  /-- The curing rate of each node in each state. -/
  rate : Finset V × M → V → ℝ
  /-- The memory after the node `v` is infected. -/
  onInfect : Finset V × M → V → M
  /-- The memory after the node `v` is cured. -/
  onCure : Finset V × M → V → M

/-- **The jump rate of the controlled SIS process.** For a contact network `N` and a controller
`c`, the rate of the transition from the state `(S, m)` to the state `(T, m')` is
`N.infectionRate S v` when `v ∉ S`, `T = insert v S` and `m' = c.onInfect (S, m) v`, and
`c.rate (S, m) v` when `v ∈ S`, `T = S.erase v` and `m' = c.onCure (S, m) v`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5: a susceptible node
`v` becomes infected at rate `∑_{u ∈ I(t)} w u v` and an infected node `u` is cured at rate
`ρ_u(t)`. Reading the rates, with the controller's memory, as a jump rate between states is
derived here. -/
noncomputable def curingJumpRate {M : Type u} [DecidableEq M] (N : ContactNetwork V)
    (c : CuringController V M) (s t : Finset V × M) : ℝ :=
  ∑ v, ((if v ∉ s.1 ∧ t = (insert v s.1, c.onInfect s v) then N.infectionRate s.1 v else 0) +
    (if v ∈ s.1 ∧ t = (s.1.erase v, c.onCure s v) then c.rate s v else 0))

/-- **The rate matrix of the controlled SIS process** on the states: off the diagonal the jump
rates `curingJumpRate`, and on the diagonal minus the total rate out of the state. Under a
policy its off-diagonal entries are nonnegative and its rows sum to zero, so it is a rate matrix
in the sense of `ProbabilityTheory.IsRateMatrix`.

Source: derived here, for the process of Yi, Shan, Wang, Paré and Johansson,
arXiv:2211.06028v2, §2.2, p. 5. -/
noncomputable def curingRateMatrix {M : Type u} [Fintype M] [DecidableEq M]
    (N : ContactNetwork V) (c : CuringController V M) :
    Matrix (Finset V × M) (Finset V × M) ℝ :=
  Matrix.of fun s t =>
    if t = s then -∑ t' ∈ univ.erase s, curingJumpRate N c s t' else curingJumpRate N c s t

/-- **A controller within the budget `r`**: in every state the curing rates are a curing
allocation of `r`, that is, nonnegative and of total at most `r`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5, the budget
`∑_u ρ_u(t) ≤ r`. -/
def IsPolicy {M : Type u} (r : ℝ) (c : CuringController V M) : Prop :=
  ∀ s : Finset V × M, ContactNetwork.IsCuringAllocation r (c.rate s)

/-! ## The modified CURE policy of the proof of Theorem 1

The source's proof (p. 10) modifies the CURE policy of Drakopoulos, Ozdaglar and Tsitsiklis in
two places: a waiting period ends when the cut of the infected set falls to
`r / (2 α (log₂ n)²)`, and inside a segment the crusade is the one the approximation algorithm
returns rather than an optimal one. `modifiedCure` is that policy, with the crusade supplied as
an ordering selector `sel`, so that the selector's guarantee is a hypothesis rather than an
assumed algorithm. -/

/-- **The memory of the modified CURE policy**: `none` during a waiting period, and
`some (B, k)` inside a segment of the crusade `crusadeOf (sel B)`, where `B` is the infected set
at which the last waiting period ended and `k` nodes of the chosen ordering of `B` have been
removed. The crusade is recomputed only after a waiting period, so the memory carries the rest
of the crusade in progress, as the index `k` into the ordering of `B`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, proof of Theorem 1, p. 10, and
Lemma 2 with its proof, p. 9, whose segments aim at the successive bags of one crusade of an
input bag `B`. -/
abbrev Memory (V : Type u) [Fintype V] := Option (Finset V × Fin (Fintype.card V + 1))

instance (V : Type u) [Fintype V] : MeasurableSpace (Memory V) := ⊤

instance (V : Type u) [Fintype V] : DiscreteMeasurableSpace (Memory V) := ⟨fun _ => trivial⟩

/-- **A bag of the crusade in progress**: the `k`-th bag of `crusadeOf (sel B)`, the node set of
the `k`-th tail of the chosen ordering of `B`. The bag `segmentBag sel B 0` is `B` itself, and
`segmentBag sel B 1` is the second bag of the crusade.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, proof of Theorem 1, p. 10 ("in
a segment, we choose the crusade given by Algorithm 1"), with Lemma 2, p. 9, whose target bag
`C` is the next bag of that crusade. -/
def segmentBag (sel : Finset V → List V) (B : Finset V) (k : ℕ) : Finset V :=
  ((sel B).drop k).toFinset

/-- **The target bag of the segment recorded by a memory**: the bag after the current one,
`segmentBag sel B (k + 1)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, Lemma 2 and its proof, p. 9,
whose target bag `C` is the next bag of the crusade. -/
def segmentTarget (sel : Finset V → List V) (B : Finset V) (k : ℕ) : Finset V :=
  segmentBag sel B (k + 1)

/-- **The end of a waiting period**: the cut of the infected set has fallen to
`r / (2 α (log₂ n)²)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, proof of Theorem 1, p. 10:
"Let the waiting period end when `c(I(t)) ≤ r/(2α log₂² n)`", which replaces the threshold
`r/8` of §3.1, p. 6. -/
def WaitingOver (N : ContactNetwork V) (r α : ℝ) (I : Finset V) : Prop :=
  cut N.w I ≤ r / (2 * α * Real.logb 2 (Fintype.card V) ^ 2)

/-- **A segment has drifted too far**: the infected set differs from the target bag by
`r / (8 d_max)` nodes, which starts a waiting period.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, Lemma 2 and its proof, p. 9:
"the curing policy will start a waiting period if `|D_t| ≥ r/(8 d_max)`", where
`D(t) = I(t) \ C`. -/
def SegmentDrifted [Nonempty V] (N : ContactNetwork V) (r : ℝ) (C I : Finset V) : Prop :=
  r / (8 * N.maxDegree) ≤ ((I \ C).card : ℝ)

/-- **The index of the next bag of the crusade**, capped at the number of nodes, past which
every bag of the crusade is empty.

Source: derived here. -/
def nextIndex (k : Fin (Fintype.card V + 1)) : Fin (Fintype.card V + 1) :=
  ⟨min (k.1 + 1) (Fintype.card V), by omega⟩

/-- **The memory after an event.** Reaching the target bag advances to the next bag of the same
crusade at once, with no waiting period and no new crusade. Drifting from the target by
`r / (8 d_max)` nodes ends the segment: a waiting period whose cut condition already holds ends
at once, so a crusade is computed immediately from the infected set reached, and otherwise a
waiting period runs until an event at which that condition holds. A crusade is computed only at
the end of a waiting period.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, proof of Theorem 1, p. 10, and
Lemma 2 with its proof, p. 9. The reading taken here is Lemma 2's: a segment's target is the
next bag of the crusade of the input bag `B`, and the crusade is recomputed only after a
waiting period, so consecutive segments walk one crusade. Section 3.1, p. 6, recomputes a
crusade at the start of every segment; the source's argument does not cover that reading, since
Lemma 2's premise is that the input bag of each segment satisfies the ending condition of a
waiting period, which a bag reached inside a segment need not. The idle waiting period is
"Wait until `c(I(t)) ≤ …`" of §3.1, p. 6, so it ends as soon as its condition holds rather than
at the next event. The event-driven form is derived here. -/
noncomputable def nextMemory [Nonempty V] (N : ContactNetwork V) (r α : ℝ)
    (sel : Finset V → List V) (m : Memory V) (I : Finset V) : Memory V :=
  open Classical in
  match m with
  | some (B, k) =>
      if I = segmentTarget sel B k.1 then some (B, nextIndex k)
      else if SegmentDrifted N r (segmentTarget sel B k.1) I then
        (if WaitingOver N r α I then some (I, 0) else none)
      else some (B, k)
  | none => if WaitingOver N r α I then some (I, 0) else none

/-- **The modified CURE policy of the proof of Theorem 1.** During a waiting period no measure
is taken: every curing rate is zero. In a segment whose target bag is `C`, the whole budget `r`
goes to one node of `I \ C`, the first in the chosen ordering of that set, and no rate is spent
once the infected set has reached the target. The memory moves between waiting periods and
segments by `nextMemory` at every event of the process.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §3.1, p. 6, "Wait until
`c(I(t)) ≤ r/8`", and §3.2, p. 6, "while no measures are taken", for the idle waiting period;
the proof of Theorem 1, p. 10, whose waiting bound counts infections only; and Lemma 2 with its
proof, p. 9, whose segments cure towards the target bag of the chosen crusade. Which node of
`I \ C` receives the budget, and the use of the whole budget on one node, are the reading taken
here: the source fixes neither. -/
noncomputable def modifiedCure [Nonempty V] (N : ContactNetwork V) (r α : ℝ)
    (sel : Finset V → List V) : CuringController V (Memory V) where
  rate := fun s v =>
    open Classical in
    match s.2 with
    | none => 0
    | some (B, k) =>
        let D : Finset V := s.1 \ segmentTarget sel B k.1
        if D.Nonempty then (if (sel D).head? = some v then r else 0) else 0
  onInfect := fun s v => nextMemory N r α sel s.2 (insert v s.1)
  onCure := fun s v => nextMemory N r α sel s.2 (s.1.erase v)

/-- **No measure is taken during a waiting period**: every curing rate is zero.

Source: derived here. -/
theorem modifiedCure_rate_none [Nonempty V] (N : ContactNetwork V) (r α : ℝ)
    (sel : Finset V → List V) (I : Finset V) (v : V) :
    (modifiedCure N r α sel).rate (I, none) v = 0 := rfl

/-- **Segments chain along one crusade**: on reaching the target bag the memory advances to the
next bag of the same crusade, whatever the cut of the infected set is, so no waiting period
intervenes and no crusade is recomputed.

Source: derived here. -/
theorem nextMemory_target [Nonempty V] (N : ContactNetwork V) (r α : ℝ)
    (sel : Finset V → List V) (B : Finset V) (k : Fin (Fintype.card V + 1)) :
    nextMemory N r α sel (some (B, k)) (segmentTarget sel B k.1) = some (B, nextIndex k) := by
  simp [nextMemory]

/-- **A drift whose waiting condition already holds starts the next crusade at once**: the
memory moves to the first bag of the crusade of the infected set reached, rather than to a
waiting period that would end only at the next event.

Source: derived here. -/
theorem nextMemory_drift [Nonempty V] (N : ContactNetwork V) (r α : ℝ)
    (sel : Finset V → List V) {B I : Finset V} {k : Fin (Fintype.card V + 1)}
    (hne : I ≠ segmentTarget sel B k.1)
    (hd : SegmentDrifted N r (segmentTarget sel B k.1) I) (hw : WaitingOver N r α I) :
    nextMemory N r α sel (some (B, k)) I = some (I, 0) := by
  simp [nextMemory, hne, hd, hw]

/-- **The modified CURE policy cures under a polylogarithmic budget.** Fix `α > 0`. There is a
constant `C > 0` such that, for every contact network on `n ≥ 2` nodes with cutwidth `𝒲`, every
budget `r > 0` with `r ≥ α 𝒲 (log₂ n)²` and `r ≥ 8 d_max log₂ n`, and every ordering selector
`sel` that returns an ordering of each nonempty bag whose crusade has width at most
`α/4 (log₂ n)² δ(A)`, the policy `modifiedCure N r α sel` stays within the budget and drives
the epidemic to extinction in expected time at most `C n (log₂ n)² / r` from every initial
infected set: the mean hitting time of the states whose infected set is empty, started from
that set and the memory the policy itself assigns to it.

This is the bound of Theorem 1 relative to the crusade guarantee, in the same form as part 1 of
the card (`MathlibExt.Combinatorics.Graph.Impedance.width_order_le_log_sq`), whose conclusion
supplies exactly the hypothesis on `sel` when the selector is the ordering of a split tree. The
policy is the one the source's proof defines, not an unspecified one. `modifiedCure` takes no
measure during a waiting period, which ends when the cut falls to `r / (2 α (log₂ n)²)`; the
crusade `crusadeOf (sel B)` is then computed from the infected set `B` at which it ended, and
the policy walks that one crusade, each segment aiming at the next bag and spending the whole
budget on one node outside it. Reaching the target bag starts the next segment of the same
crusade at once, with no waiting period and no new crusade; only drifting from the target by
`r / (8 d_max)` nodes ends the segment, and a crusade is computed afresh as soon as the waiting
condition holds. This is Lemma 2's reading, recorded on `nextMemory`; under §3.1's reading, in
which a crusade is recomputed at the start of every segment, Lemma 2's premise that each
segment's input bag satisfies the ending condition of a waiting period need not hold, so the
source's argument does not cover it.

The source does not prove this statement, and this statement is not the whole of Theorem 1.
Theorem 1 asserts a **polynomial-time** curing algorithm achieving the bound. Neither the
running time of the selector nor the existence of a polynomial-time selector meeting the width
hypothesis is formalized here: `sel` is a hypothesis of the statement, and its guarantee is the
conclusion of the source's Theorem 2, which is not used. An unrestricted existential — some
controller with the bound — is weaker than Theorem 1 in a different way, since it follows from
the CURE policy with an optimal crusade and needs neither Theorem 2 nor Algorithm 1; it is not
stated here.

The controller has a memory, so the policy is history-dependent, as the source's is: the memory
carries the input bag of the crusade in progress and the index of the current bag along it, or
the waiting flag, which is what the source's policy uses,
and the process stays a Markov chain on the pairs. The memory is finite and carries the
discrete measurable structure, in which every set is measurable, so the mean hitting time is
the integral of a measurable function. A coarser structure would leave `∫⁻` a lower integral,
which a controller could make small without curing along any crusade.

The constant `C` comes after `α` but before the network, so it does not depend on the network,
which is what the source's `O(n log² n / r)` asks for. The restriction to `n ≥ 2` excludes the
one-node network, where `(log 1)² = 0` would make the bound `0` while curing one infected node
takes expected time at least `1 / r`. The logarithms are to base two, as the source's proof of
its Theorem 1 writes them; the constant `8` is fixed there, so its base cannot be absorbed into
a constant.

Source claims: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, Theorem 1, p. 8: the
curing algorithm achieving the bound runs in polynomial time.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, Theorem 1, p. 8: "Given a graph
`G`, suppose the curing budget `r ≥ max{α𝒲 log² n, 8 d_max log n}`, where `𝒲` is the cutwidth of
graph `G` and `α` is a fixed constant. Then, there exists a polynomial-time curing algorithm
such that the expected extinction time is at most `O(n log² n/r)`"; its proof, p. 10, which
assumes `r ≥ α𝒲 log₂² n` and `r ≥ 8 d_max log₂ n`, ends a waiting period at
`c(I(t)) ≤ r/(2α log₂² n)` and takes the crusade of Algorithm 1 in a segment; and Lemma 2 with
its proof, p. 9, whose target bag `C` satisfies `c(C) ≤ α/4 · log₂² n · δ(B)` and whose segment
ends at `|I \ C| ≥ r/(8 d_max)`. -/
theorem_wanted modifiedCure_lintegral_extinctionTime_le :
    ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V],
        2 ≤ Fintype.card V → ∀ (N : ContactNetwork V) (r : ℝ), 0 < r →
        α * cutwidth N.w * Real.logb 2 (Fintype.card V) ^ 2 ≤ r →
        8 * N.maxDegree * Real.logb 2 (Fintype.card V) ≤ r →
        ∀ sel : Finset V → List V,
        (∀ A : Finset V, A.Nonempty → sel A ∈ orderings A) →
        (∀ A : Finset V, A.Nonempty →
          width N.w (crusadeOf (sel A)) ≤
            α / 4 * Real.logb 2 (Fintype.card V) ^ 2 * impedance N.w A) →
        IsPolicy r (modifiedCure N r α sel) ∧
          ∃ hQ : IsRateMatrix (curingRateMatrix N (modifiedCure N r α sel)),
            ∀ S₀ : Finset V,
              ∫⁻ ω, ctmcHittingTime (curingRateMatrix N (modifiedCure N r α sel))
                    (S₀, nextMemory N r α sel none S₀) {s | s.1 = ∅} ω
                  ∂ctmcInputMeasure hQ ≤
                ENNReal.ofReal
                  (C * Fintype.card V * Real.logb 2 (Fintype.card V) ^ 2 / r)

end WantedExt.Biology.Epidemiology.ImpedanceCuringWanted
