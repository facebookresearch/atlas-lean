# Matching markets: from blocking pairs to checked guarantees

Two applicants each prefer a different program, and each program prefers the applicant who did not choose it. Both ways of filling the seats are stable: somebody may want a different partner, but a move needs the agreement of the other side. Once a pair can be unacceptable, even the largest feasible matching can be unstable. This fourteen-week undergraduate course asks which assignments a market can sustain, which procedures find them, who gains when the procedure changes, and when telling the truth is safe. Work through it with pencil and paper; a few lines of code help in Weeks 3, 9, 12 and 14 but are never required.

**Before starting.** You need functions and partial functions, finite sets, strict total orders, permutations, induction on a natural-number measure, and directed graphs. Read the [matching markets roadmap](../../blueprint/roadmap/GameTheory/matching-markets/README.md) for the topic map; it also points to the stable marriage model and the deferred-acceptance algorithm, which live in neighboring roadmap areas.

**How to use the proof links.** Work each problem on paper first. Each of the 42 numbered solutions links to its Lean proof; the [solutions client](examples/MatchingMarketsSolutions.lean) imports the declarations together. The [capstone](examples/MatchingMarkets.lean) runs both orientations of deferred acceptance and checks the admissions, housing and exchange examples. The Week 14 research snapshot distinguishes formal bounds from literature claims and finite enumerations.

**Conventions.** "$a \succ_i b$" means agent $i$ strictly prefers $a$ to $b$; all preferences are strict. $\varnothing$ is the outside option (remaining unmatched, or leaving a seat empty). A partner is *acceptable* to $i$ when $i$ ranks it above $\varnothing$. Lists are written best first. In the library, `lt a b` means *a is preferred*, and a lower numerical rank is better.

## Dependency map

```
W1 feasibility, IR ──► W2 blocking vs size ──► W3 running DA ──► W4 side choice
        │                     │                      │                 │
        │                     ├──────────────► W5 lattice ◄────────────┤
        │                     │                      │                 │
        │                     └──► W6 quotas, slots ─┴─► W7 rural hospitals
        │                                            │
        │                                W8 incentives (needs W3–W5)
        │
        ├──► W9 TTC ──► W10 cores and TTC incentives
        │
        └──► W11 choice over contracts ──► W12 generalized DA (uses W5 order ideas,
                                                feeds back into W6–W8 for admissions)
W2 + W9 ──► W13 exchange cycles with a length cap
all ──► W14 capstone and the counting frontier
```

Arrows mean "is used in the proofs of". Week 8 uses Week 5 only through the existence and uniqueness of the proposer-optimal stable matching. Week 12 returns to admissions: its responsive-choice specialization gives the resident incentive result promised in Week 8.

---

## Week 1. Whom can a market match?

**Model.** A finite set $I$ of applicants and a finite set $P$ of programs. Each applicant strictly ranks $P \cup \{\varnothing\}$; each program strictly ranks $I \cup \{\varnothing\}$, and a program with quota $q_p$ uses that ranking for each seat. An *assignment* gives each applicant at most one program. It is *feasible* when no program receives more than its quota. It is *individually rational* (IR) when nobody is worse off than with the outside option: for every applicant, $\neg(\varnothing \succ_i \mu(i))$, and for every program and every applicant it holds, $\neg(\varnothing \succ_p i)$. Feasibility is about counting seats; IR is about willingness. Neither implies the other. Lean’s [`Assignment`](../../MathlibExt/GameTheory/Matching/CollegeAdmissions.lean#L100) bundles the quota bound with the assignment map.

**Worked example: a one-seat offer.** One applicant $A$, one program $x$ with one seat. $A: x \succ \varnothing$. $x: \varnothing \succ A$ (the program prefers an empty seat, say because $A$ lacks a required qualification).

Trace the offer: $A$ applies to $x$; $x$ compares $A$ with keeping the seat empty and declines. Now test both assignments.

- $\{A\text{–}x\}$ is feasible (one applicant, one seat). The applicant's IR inequality $\neg(\varnothing \succ_A x)$ holds. The program's IR inequality $\neg(\varnothing \succ_x A)$ fails. So the assignment is feasible but not IR.
- The empty assignment is feasible and IR. The only pair that could object is $(A, x)$, and $x$ does not find $A$ acceptable. Nobody objects, so the empty assignment is stable in the sense of Week 2.

**Test values.** Feasible assignments: 2. IR assignments: 1. Stable assignments: 1. A checker that reports two stable assignments is treating feasibility as acceptability.

**Checked problem.** Can a one-seat matching have no blocking pair and still violate individual rationality? Yes: the program prefers a vacancy. [`feasible_without_blocks_not_ir`](../../MathlibExtTest/GameTheory/Matching/UnacceptablePartner.lean#L31) proves it, and [`empty_stable`](../../MathlibExtTest/GameTheory/Matching/UnacceptablePartner.lean#L29) proves the empty alternative is stable.

**Sources.** Gale and Shapley (1962), §2, for the two-sided model; the *Handbook of Computational Social Choice* (2016), §14.2.1, for acceptability and individual rationality.

### Exercises

**1.1 (trace).** Applicants $A, B$; program $x$ with one seat. $A: x \succ \varnothing$; $B: \varnothing \succ x$; $x: B \succ A \succ \varnothing$. List all feasible assignments and mark the IR ones.

**1.2 (inference).** In a one-to-one market with $n$ applicants, $n$ programs and every quota equal to 1, count the feasible assignments as a function of $n$, and give the value for $n = 2$. Then show that if every agent ranks $\varnothing$ last, every feasible assignment is IR.

**1.3 (proof or counterexample).** Prove that in a one-to-one market an assignment is IR exactly when every matched pair is mutually acceptable. Then decide whether "every feasible assignment that gives each matched applicant an acceptable program is IR" is true.

### Solutions

**1.1.** With one seat, the feasible assignments are: nobody placed; $A$ at $x$; $B$ at $x$. Placing both is infeasible. The empty assignment is IR. $\{A\text{–}x\}$ is IR: $A$ prefers $x$ to $\varnothing$ and $x$ prefers $A$ to $\varnothing$. $\{B\text{–}x\}$ is not IR, because $B$ prefers $\varnothing$ to $x$. The program's willingness does not rescue it. **Lean:** [`w11_cases`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L86), [`w11_distinct`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L101), [`w11_ir`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L107).

**1.2.** Choose $k$ applicants to match, $k$ programs to receive them, and a bijection between the chosen sets: $\binom{n}{k}^2 k!$ ways. Summing, the number of feasible assignments is $\sum_{k=0}^{n} \binom{n}{k}^2 k!$. For $n = 2$ this is $1 + 4 + 2 = 7$. If $\varnothing$ is last for everyone, then $\varnothing \succ_i \mu(i)$ is impossible for any program $\mu(i)$, and $\varnothing \succ_p i$ is impossible for any applicant, so both IR inequalities hold for every matched pair. **Lean:** [`natCard_pequiv_fin`](../../MathlibExt/Combinatorics/Enumerative/PartialMatchingCount.lean#L102), [`natCard_pequiv_fin_two`](../../MathlibExt/Combinatorics/Enumerative/PartialMatchingCount.lean#L110), [`isIR_of_isCompleteList`](../../MathlibExt/GameTheory/Matching/IndividualRationality.lean#L65).

**1.3.** If $\mu(i) = p$, the two IR inequalities for this pair are $\neg(\varnothing \succ_i p)$ and $\neg(\varnothing \succ_p i)$. Because preferences are strict and $p \neq \varnothing$, $\neg(\varnothing \succ_i p)$ is equivalent to $p \succ_i \varnothing$, which is acceptability; likewise for $p$. Unmatched agents satisfy IR trivially. Hence IR is equivalent to mutual acceptability of every matched pair. The second statement is false: the worked example gives $A$ the acceptable program $x$, but $x$ does not accept $A$. Acceptability must hold on both sides. (The library states the first equivalence as part of `isStableSingle_iff_acceptable`.) **Lean:** [`isIR_iff_acceptable`](../../MathlibExt/GameTheory/Matching/IndividualRationality.lean#L43), [`w13_counterexample`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L116).

---

## Week 2. Blocking versus size

**Definitions.** In a one-to-one market, a pair $(i, p)$ *blocks* $\mu$ if $p \succ_i \mu(i)$ and $i \succ_p \mu(p)$, where $\mu(p)$ may be $\varnothing$. With quotas, the applicant must still strictly prefer the program to the current assignment. The program side has two forms. A *vacancy block*: $p$ has fewer than $q_p$ applicants and finds $i$ acceptable. A *replacement block*: $p$ prefers $i$ to one of its incumbents. A *feasible* assignment is stable exactly when it is IR and no pair blocks it. For example, suppose two applicants both get their only program, the program accepts both, and it has just one seat. No applicant wants to switch, and each assigned pair is acceptable. The assignment is nevertheless infeasible, hence not stable.

**Worked example: maximum size is not stability.** Applicants $A, B$; programs $x, y$, one seat each. The mutually acceptable edges are $Ax$, $Ay$ and $Bx$; $B$ and $y$ do not accept each other.

- $A: x \succ y \succ \varnothing$; $B: x \succ \varnothing$.
- $x: A \succ B \succ \varnothing$; $y: A \succ \varnothing$.

For this table, consider only quota-feasible assignments using mutually acceptable edges, so IR is automatic. There are five. Enumerate every blocking pair:

| Assignment | Blocking pairs |
|---|---|
| nobody matched | $(A,x)$ vacancy, $(A,y)$ vacancy, $(B,x)$ vacancy |
| $\{Bx\}$ | $(A,x)$ replacement of $B$, $(A,y)$ vacancy |
| $\{Ay\}$ | $(A,x)$ vacancy, $(B,x)$ vacancy |
| $\{Ay, Bx\}$ | $(A,x)$ replacement of $B$ |
| $\{Ax\}$ | none |

The unique stable assignment, $\{Ax\}$, has size 1. The size-2 assignment $\{Ay, Bx\}$ is the maximum matching in the acceptable graph, and $A$ and $x$ block it: $A$ prefers $x$ to $y$, and $x$ prefers $A$ to its incumbent $B$. Note the two program-side reasons. In $\{Ay\}$, $x$ blocks with $A$ through a vacancy; in $\{Ay, Bx\}$, the same pair blocks by replacing an incumbent.

**Test values.** Assignments over acceptable edges: 5. Stable: 1, of size 1. Maximum size: 2. If a checker counts seven assignments, it has included pairs involving $B$ and $y$, which fail IR.

**Checked problem.** Which outcome could a mutually acceptable pair overturn? [`full_blocked`](../../MathlibExtTest/GameTheory/Matching/StabilityAndSize.lean#L36) exhibits the block in the size-two outcome; [`unique_stable`](../../MathlibExtTest/GameTheory/Matching/StabilityAndSize.lean#L39) and [`cardinality_contrast`](../../MathlibExtTest/GameTheory/Matching/StabilityAndSize.lean#L63) prove the stable outcome is unique and strictly smaller. Every mutually acceptable matching has at most twice the size of a stable one. See [`card_le_twice_of_isStable`](../../MathlibExt/GameTheory/Matching/StableSizeBound.lean#L32).

**Sources.** Gale and Shapley (1962), §§2–3; *Handbook of Computational Social Choice*, §14.2.1.

### Exercises

**2.1 (trace).** For the worked market, explain each entry of the table for $\{Bx\}$, saying for each pair which inequality holds on each side.

**2.2 (inference).** Without enumerating, prove that $B$ is unmatched in every stable assignment of the worked market.

**2.3 (proof or counterexample).** Prove that every stable matching is *maximal* in the acceptable graph: no acceptable edge joins two unmatched agents. Deduce that a stable matching has at least half the size of a maximum matching, and show the bound is attained.

### Solutions

**2.1.** $(A,x)$: $A$ is unmatched and finds $x$ acceptable, so $x \succ_A \varnothing = \mu(A)$; $x$ holds $B$ and $A \succ_x B$. This is a replacement block. $(A,y)$: again $y \succ_A \varnothing$; $y$ is empty and finds $A$ acceptable: a vacancy block. $(B,x)$ is not a block because they are already matched; $(B,y)$ is not an acceptable edge. **Lean:** [`w2_blocks_Bx`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L177), [`w21_Ax`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L215), [`w21_Ay`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L220), [`w21_B`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L226).

**2.2.** Suppose $B$ is matched in a stable $\mu$. Then $\mu(B) = x$, since $x$ is $B$'s only acceptable program. $A$ is then at $y$ or unmatched; in both cases $x \succ_A \mu(A)$. Also $A \succ_x B$. So $(A,x)$ blocks $\mu$, a contradiction. **Lean:** [`w22`](../../MathlibExtTest/GameTheory/Matching/WeeksOneTwoSolutions.lean#L234).

**2.3.** If $i$ and $p$ are unmatched and mutually acceptable, then $p \succ_i \varnothing = \mu(i)$ and $i \succ_p \varnothing = \mu(p)$, so $(i,p)$ blocks. Hence a stable $\mu$ is maximal. For the bound, let $M^*$ be a maximum matching. Each edge of $M^*$ has an endpoint matched in $\mu$, otherwise maximality fails. Each edge of $\mu$ has two endpoints, and each endpoint lies in at most one edge of $M^*$. So $|M^*| \le 2|\mu|$. The worked market attains it: $|M^*| = 2$, $|\mu| = 1$. **Lean:** [`not_acceptable_at_both_of_single`](../../MathlibExt/GameTheory/Matching/StableSizeBound.lean#L22), [`card_le_twice_of_isStable`](../../MathlibExt/GameTheory/Matching/StableSizeBound.lean#L32), [`cardinality_contrast`](../../MathlibExtTest/GameTheory/Matching/StabilityAndSize.lean#L63).

---

## Week 3. Running deferred acceptance

**Setting.** $n$ proposers and $n$ receivers, each with a complete strict ranking of the other side. A ranking is a permutation $\sigma$ with $\sigma(k)$ the $k$-th choice. The algorithm keeps, for each proposer, the number of proposals made, and for each receiver, the proposer she holds (if any).

**The step.** Choose the least-numbered proposer who is held by nobody and still has a receiver left to try. He proposes to his next choice. She holds whichever of him and her current holder she ranks higher (him, if she held nobody); the other is rejected. Repeat until no proposer can propose. The library runs this with a budget of $n^2$ steps and proves the budget is never the reason it stops.

**Worked trace.** Proposers $A, B, C$; receivers $x, y, z$.

- $A: x, y, z$; $B: x, z, y$; $C: y, x, z$.
- $x: B, A, C$; $y: A, C, B$; $z: A, B, C$.

| Step | Proposal | Response | Holders after the step |
|---|---|---|---|
| 1 | $A \to x$ | $x$ holds $A$ | $x{:}A$ |
| 2 | $B \to x$ | $x$ prefers $B$; rejects $A$ | $x{:}B$ |
| 3 | $A \to y$ | $y$ holds $A$ | $x{:}B$, $y{:}A$ |
| 4 | $C \to y$ | $y$ prefers $A$; rejects $C$ | unchanged |
| 5 | $C \to x$ | $x$ prefers $B$; rejects $C$ | unchanged |
| 6 | $C \to z$ | $z$ holds $C$ | $x{:}B$, $y{:}A$, $z{:}C$ |

Output: $A\text{–}y$, $B\text{–}x$, $C\text{–}z$, after 6 proposals.

*Provisional holder versus final partner.* After step 1, $x$ holds $A$; her final partner is $B$. Holding is not acceptance until the end.

*A rejected suitor's bound.* $A$ was rejected by $x$ at step 2. The algorithm's key invariant says that a proposer is never rejected by a receiver who is his partner in some stable matching. Hence no stable matching pairs $A$ with $x$, and every stable partner of $A$ has rank at least 1 in his list.

*The measure.* Let $r = \sum_m (n - \text{proposals}_m)$. It starts at $n^2 = 9$ and each proposal lowers it by exactly 1, so at most $n^2$ proposals occur. Here $r$ ends at 3. The bound counts proposals, not running time: finding the next free proposer by scanning costs extra work, so the array implementation is slower than the textbook queue version, and that difference is irrelevant to the proposal count.

*The base case.* With $n = 0$ nobody proposes, $r = 0$, and the output is the empty matching, which is vacuously stable.

**Test values.** Proposals: 6; final $r$: 3. Running the receivers as proposers on the same market takes 5 proposals and gives the same matching: this market has exactly one stable matching.

**Checked problem.** Why is a temporary hold not a promise? The [provisional-holder client](../../CSLibExtTest/Algorithms/Lean/Matching/ProvisionalHolders.lean) follows a proposal displacing its initial holder and counts the eventual proposals. For arbitrary rankings, use [`inv_propose`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapley.lean#L291), [`le_rank_of_rejected`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapley.lean#L260) and [`sum_next_galeShapley_le`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapley.lean#L499). In the sequential complete-list algorithm the last receiver visited gives the sharper proposal bound from Exercise 3.2. See [`sum_next_le_last_receiver`](../../CSLibExt/Algorithms/Lean/Matching/LastProposalBound.lean#L52). Read the three-by-three holder vector after each of the six offers: [`trace_holders`](../../CSLibExtTest/Algorithms/Lean/Matching/ThreeApplicantTrace.lean#L46).

**Sources.** Gale and Shapley (1962), §3; *Handbook of Computational Social Choice*, §14.2.2.

### Exercises

**3.1 (trace).** Run the algorithm on the worked market with the receivers proposing. Record each step and the final matching.

**3.2 (inference).** Prove the sharper bound of at most $n(n-1) + 1$ proposals for $n \ge 1$, and give a two-by-two market that attains it.

**3.3 (proof or counterexample).** Decide whether a receiver's final partner is always the first proposer she held. Then prove that the proposer a receiver holds only improves over time, so her final partner is the best proposer who ever proposed to her.

### Solutions

**3.1.** $x$ proposes to $B$ (held); $y$ proposes to $A$ (held); $z$ proposes to $A$, who prefers $y$ and rejects $z$; $z$ proposes to $B$, who prefers $x$ and rejects $z$; $z$ proposes to $C$ (held). Five proposals; matching $A\text{–}y$, $B\text{–}x$, $C\text{–}z$, as before. **Lean:** [`reverse_holders_and_counts`](../../CSLibExtTest/Algorithms/Lean/Matching/ThreeApplicantTrace.lean#L90).

**3.2.** Consider the moment just before the final proposal. Some receiver has not yet received any proposal: otherwise every receiver would hold someone, so all $n$ proposers would be held and the algorithm would already have stopped. No proposer has proposed to that receiver, so each has made at most $n-1$ proposals. That gives at most $n(n-1)$ proposals before the last one, hence at most $n(n-1)+1$ in total. For $n = 2$: $A: x, y$; $B: x, y$; $x: B, A$; $y$ arbitrary. $A \to x$, $B \to x$ ($A$ rejected), $A \to y$: three proposals, which equals $2 \cdot 1 + 1$. **Lean:** [`sum_next_le_last_receiver`](../../CSLibExt/Algorithms/Lean/Matching/LastProposalBound.lean#L52), [`three_proposals_two_applicants`](../../CSLibExtTest/Algorithms/Lean/Matching/ThreeApplicantTrace.lean#L113).

**3.3.** False: in the worked trace $x$ first held $A$ and ended with $B$. For the monotonicity claim, a receiver's holder changes only when a proposer she ranks strictly higher arrives; otherwise it stays. By induction on the steps, her holder is the best proposer who has proposed to her so far. At the end, it is the best proposer who ever proposed to her. **Lean:** [`provisional_vs_final`](../../CSLibExtTest/Algorithms/Lean/Matching/ThreeApplicantTrace.lean#L54), [`holder_beats_offers`](../../CSLibExtTest/Algorithms/Lean/Matching/ThreeApplicantTrace.lean#L100), [`holder_propose`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapley.lean#L184), [`newHolder_cases`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapley.lean#L278).

---

## Week 4. Which side proposes, and the acceptance case

**The market.** Applicants $A, B$; programs $x, y$; complete lists.

- $A: x, y$; $B: y, x$.
- $x: B, A$; $y: A, B$.

There are two perfect matchings: *straight* $\{A\text{–}x, B\text{–}y\}$ and *crossed* $\{A\text{–}y, B\text{–}x\}$.

**Analyze all four pairs under each matching.**

- Straight. $(A,x)$ and $(B,y)$ are matched. $(A,y)$: $A$ prefers his partner $x$ to $y$, so no. $(B,x)$: $B$ prefers his partner $y$, so no. Stable, and the reason is on the applicants' side: **no applicant wants the other program**.
- Crossed. $(A,y)$ and $(B,x)$ are matched. $(A,x)$: $A$ wants $x$, but $x$ prefers its partner $B$. $(B,y)$: $B$ wants $y$, but $y$ prefers its partner $A$. Stable, and now the reason is on the programs' side: **no program wants the other applicant**.

**Run both orientations.** Applicants propose: $A \to x$, $B \to y$, nobody rejected; output straight, after 2 proposals. Programs propose: $x \to B$, $y \to A$; output, written program by program, is $x\text{–}B$, $y\text{–}A$. Inverting it to read applicant by applicant gives crossed. Forgetting the inversion is the most common bug in a checker for this example.

**Who gains.** Each applicant gets a first choice under straight and a second choice under crossed; each program gets the reverse. Flipping the proposing side helps one side exactly as it hurts the other. This illustrates the opposition of interests among stable matchings, not an incentive impossibility. In this complete-list market nobody can gain by misreporting under either orientation (Exercise 4.3).

**Checked problem.** Compute both orientations before inspecting their stability. [`applicant_proposing`](../../CSLibExtTest/Algorithms/Lean/Matching/OpposingPriorities.lean#L31), [`program_proposing`](../../CSLibExtTest/Algorithms/Lean/Matching/OpposingPriorities.lean#L35) and [`no_blocking_pairs`](../../CSLibExtTest/Algorithms/Lean/Matching/OpposingPriorities.lean#L53) give the outcomes and check every pair. [`feasible_classification`](../../CSLibExtTest/Algorithms/Lean/Matching/OpposingPriorities.lean#L64) exhausts the bijections; [`inversion_matters`](../../CSLibExtTest/Algorithms/Lean/Matching/OpposingPriorities.lean#L99) demonstrates why the reverse result must be inverted, using a 3-cycle.

**Sources.** Gale and Shapley (1962): Theorem 1 (existence) and, in §5 of the published article, Theorem 2 (every applicant weakly prefers the applicant-proposing outcome to every other stable matching).

### Exercises

**4.1 (trace).** Compute the proposal count and the final value of the measure $r$ from Week 3 for each orientation.

**4.2 (inference).** Show that this market has exactly two stable matchings, using complete lists and equal sides to rule out partial matchings. Then deduce from the optimality theorem which stable matching each side prefers.

**4.3 (proof or counterexample).** Claim: "Because this market has two stable matchings, some agent can gain by misreporting under applicant-proposing DA." Decide the claim when reports must be complete strict lists, then when a program may declare an applicant unacceptable.

### Solutions

**4.1.** Each orientation makes 2 proposals. With $n = 2$, $r$ starts at 4 and ends at 2. **Lean:** [`proposal_counts`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L66), [`remaining_values`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L72).

**4.2.** With complete lists, an unmatched applicant and an unmatched program would block each other, and with equal sides an unmatched applicant forces an unmatched program. So every stable matching is perfect. Of the two perfect matchings, both are stable by the pair analysis. Applicant-proposing DA gives straight, so by Theorem 2 every applicant weakly prefers straight to crossed (strictly, here). Program-proposing DA gives crossed, the program-optimal outcome. **Lean:** [`isStable_iff`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L108), [`top_and_bottom`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L117), [`isSome_of_isStableSingle_withSingleLast`](../../MathlibExt/GameTheory/Matching/RuralHospitals.lean#L208).

**4.3.** *Complete lists.* Under applicant-proposing DA the outcome is straight. Each applicant already has a first choice. Program $x$'s only other complete report is $A, B$: the run is again $A \to x$, $B \to y$, so $x$ keeps $A$. The same holds for $y$. Nobody gains, and the claim is false in this domain. In fact the two-sided truthfulness of applicant-proposing DA on all complete strict two-by-two profiles is proved in the Week 8 client. *Truncation allowed.* If $x$ reports "$B$ only", the run is: $A \to x$ rejected as unacceptable; $B \to y$ held; $A \to y$, and $y$ prefers $A$, rejecting $B$; $B \to x$ held. The outcome is crossed, and $x$ gains $B$. So the two-by-two market supports a manipulation claim only in a domain that permits truncation. Roth's impossibility (Week 8) needs a three-by-three market and holds with complete lists. **Lean:** [`report_x_complete`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L132), [`report_y_complete`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L143), [`x_gains_by_truncation`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L230).

---

## Week 5. Stable matchings form a lattice

**Setting.** Balanced one-to-one markets with complete strict preferences. For stable matchings $\mu, \nu$ write $\mu \le \nu$ when every applicant weakly prefers $\nu$ to $\mu$. Strictness makes this a partial order.

**Conway's join.** Give each applicant the better of his partners in $\mu$ and $\nu$. When both are stable, three things hold (Conway, as reported by Knuth 1976): the result is a matching (no two applicants pick the same program), it is stable, and every program receives the *worse* of its two partners. The applicant-wise *meet* (each applicant takes the worse partner) is the dual. Together they make the stable matchings a distributive lattice whose top is the applicant-proposing outcome and whose bottom is the program-proposing outcome.

**Worked example: an order that is not total.** Take two disjoint copies of the Week 4 market: block 1 with applicants $A_1, B_1$ and programs $x_1, y_1$, block 2 with $A_2, B_2, x_2, y_2$. Each agent ranks the two partners in its own block as in Week 4, then the two in the other block.

*Only in-block matchings are stable.* If some applicant of block 1 holds a block-2 program, then, since the blocks have equal size, some block-1 program holds a block-2 applicant; that block-1 applicant and block-1 program prefer each other to their partners, so they block. Hence every stable matching is a pair (block-1 stable matching, block-2 stable matching), giving four: $(S,S)$, $(S,C)$, $(C,S)$, $(C,C)$ with $S$ straight and $C$ crossed.

*Order.* Applicants prefer $S$ in each block, so $(S,S)$ is the top and $(C,C)$ the bottom. $(S,C)$ and $(C,S)$ are incomparable: $A_1$ prefers the first, $A_2$ the second. Their join gives each applicant his better partner, $(S,S)$; their meet is $(C,C)$. In the join every program gets its worse partner: $x_1$ gets $A_1$ (its second choice) rather than $B_1$.

**Test values.** Stable matchings: 4. Comparable pairs (excluding equal ones): 5 of 6. Applicant-proposing DA returns $(S,S)$; program-proposing returns $(C,C)$.

**Checked problem.** Which of two incomparable outcomes is the join? [`stableJoin`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L259) and [`stableMeet`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L264) realize the pointwise operations on the stable matching type. The [four-person exercise](../../CSLibExtTest/Algorithms/Lean/Matching/GaleShapleyLatticeTests.lean) computes both bounds. [`top_eq_gsMatching`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapleyLattice.lean#L46) and [`bot_eq_gsMatching_symm`](../../CSLibExt/Algorithms/Lean/Matching/GaleShapleyLattice.lean#L54) identify the endpoints.

**Sources.** Knuth (1976), reporting Conway; Gusfield and Irving (1989), §1.3.1; *Handbook of Computational Social Choice*, §14.2.2, text preceding Theorem 14.6; Roth (2008), §2.1, Theorem 3 (opposition).

### Exercises

**5.1 (trace).** For the worked example, write the join and meet of $(S,C)$ and $(C,S)$ partner by partner, and check that each program's partner in the join is the worse of its two.

**5.2 (inference).** Using only the join theorem and the fact that stability does not depend on which side is called the applicants, prove that the applicant-wise meet of two stable matchings is a stable matching.

**5.3 (proof or counterexample).** Show that the applicant-wise join of two perfect matchings that are not both stable need not be a matching.

### Solutions

**5.1.** Join: $A_1\text{–}x_1$, $B_1\text{–}y_1$, $A_2\text{–}x_2$, $B_2\text{–}y_2$. Meet: $A_1\text{–}y_1$, $B_1\text{–}x_1$, $A_2\text{–}y_2$, $B_2\text{–}x_2$. In block 1, $x_1$'s partners are $A_1$ in $(S,C)$ and $B_1$ in $(C,S)$; $x_1: B_1 \succ A_1$, and the join gives $A_1$, the worse. The other three programs are checked the same way. **Lean:** [`SC_sup_CS`](../../CSLibExtTest/Algorithms/Lean/Matching/GaleShapleyLatticeTests.lean#L96), [`SC_inf_CS`](../../CSLibExtTest/Algorithms/Lean/Matching/GaleShapleyLatticeTests.lean#L106), [`not_lt_sup_symm_left`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L421), [`not_lt_sup_symm_right`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L426).

**5.2.** Exchange the sides: programs become the proposing side. Both matchings remain stable (the library's `isStable_symm_iff`). The join theorem in the exchanged market gives each program the better of its two partners, yields a stable matching, and gives each applicant the worse of his two partners. Read back in the original market, it is stable and gives each applicant his worse partner: it is the applicant-wise meet. **Lean:** [`stableMeet`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L264), [`inf_symm_apply`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L394), [`inf_apply_eq_or`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L402), [`not_lt_inf_apply_left`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L441), [`not_lt_inf_apply_right`](../../MathlibExt/GameTheory/Matching/StableMatchingDistribLattice.lean#L446).

**5.3.** Applicants $A, B, C$ and programs $x, y, z$, with $A: x, y, z$ and $B: x, z, y$. Let $\mu_1 = \{A\text{–}x, B\text{–}y, C\text{–}z\}$ and $\mu_2 = \{A\text{–}y, B\text{–}x, C\text{–}z\}$. $A$'s better partner is $x$; $B$'s better partner is also $x$. The join assigns $x$ twice, so it is not a matching. The library's injectivity lemma `menJoinFun_injective` assumes both matchings are stable for exactly this reason. **Lean:** [`not_isStable_μ₂`](../../CSLibExtTest/Algorithms/Lean/Matching/LatticeExercises.lean#L64), [`not_injective_menJoinFun`](../../CSLibExtTest/Algorithms/Lean/Matching/LatticeExercises.lean#L76).

---

## Week 6. Admissions with quotas and priorities

**Model.** Finite residents and programs; quotas $q_p \ge 0$, including 0. Residents strictly rank programs and $\varnothing$. Programs strictly rank individual residents and $\varnothing$ (a priority order). Only the pairwise consequences of responsive preferences are used: a program wants an acceptable resident for a vacancy, and prefers to replace an incumbent by a higher-priority resident one for one. Among quota-feasible assignments, stability is IR plus no vacancy or replacement block (Week 2). Feasibility forces the roster of a quota-zero program to be empty; it has neither a vacancy nor an incumbent to replace.

**Seats as copies.** Replace program $p$ by $q_p$ unit-capacity copies $(p,0), \dots, (p, q_p - 1)$. A resident ranks the copies of $p$ consecutively where $p$ stood, smaller index first; every copy ranks residents as $p$ does. The *sorted lift* of a feasible assignment seats each incumbent of $p$ at copy $(p, k)$, where $k$ is the number of incumbents $p$ ranks above that resident. Two facts from the library: a feasible assignment is stable exactly when its sorted lift is stable in the copies market, and forgetting indices is a bijection between stable assignments and stable matchings of copies.

**Worked example: indices matter.** Residents $r_1, r_2, r_3$; program $x$ with quota 2 and priority $r_1 \succ r_2 \succ r_3 \succ \varnothing$; program $y$ with quota 0. Every resident ranks $x \succ y \succ \varnothing$.

- The unique stable assignment puts $r_1, r_2$ at $x$ and leaves $r_3$ unmatched. $y$ cannot block: it has no seat.
- $\{r_1, r_3\}$ at $x$ is unstable: $r_2$ replaces $r_3$.
- Sorted lift of the stable assignment: $r_1 \to (x,0)$, $r_2 \to (x,1)$. The *unsorted* placement $r_2 \to (x,0)$, $r_1 \to (x,1)$ is blocked in the copies market by $r_1$ and $(x,0)$: $r_1$ prefers the smaller index, and copy $(x,0)$ ranks $r_1$ above $r_2$. The original assignment is stable; only the arbitrary choice of seats created the block.

**Existence and optimality.** Run resident-proposing DA on the copies (with outside options), then forget the indices. The result is stable in the original market, and every resident weakly prefers it, in original college preferences, to every stable assignment: a resident's ranking of copies refines her ranking of programs, and the sorted lift of any stable assignment is a stable matching of copies to which the copies-market optimality applies. Running DA with the copies proposing also gives, after forgetting indices, a stable assignment; how programs compare rosters at that outcome requires a comparison of sets and is discussed only informally here.

**Checked problem.** Can an incumbent change artificial seats without changing colleges? See [`stable_lift_iff`](../../MathlibExt/GameTheory/Matching/CollegeAdmissions.lean#L468) and the [sorted-roster test](../../MathlibExtTest/GameTheory/Matching/CollegeAdmissions.lean). [`iterate_proposalStep_eq_proposals`](../../MathlibExt/GameTheory/Matching/ProposalIterations.lean#L26) identifies the finite offer iteration with its least fixed point. [`residentDA_optimal`](../../MathlibExt/GameTheory/Matching/ResidentDeferredAcceptance.lean#L39) is stated in the original college preferences; [`exists_collegeOptimal_stable`](../../MathlibExt/GameTheory/Matching/CollegeOptimal.lean#L31) compares priority-sorted rosters slot by slot. Inspect the seats assigned by the sorted lift in the worked market: [`sorted_lift`](../../MathlibExtTest/GameTheory/Matching/SortedAdmissionsRoster.lean#L108).

**Sources.** Gale and Shapley (1962), §4; *Handbook of Computational Social Choice*, §§14.2.1–2. Roth (2008), §2.2, for the reduction to copies.

### Exercises

**6.1 (trace).** Program $z$ has quota 3 and priority $t_3 \succ t_1 \succ t_4 \succ t_2 \succ \varnothing$. Its roster is $\{t_1, t_2, t_3\}$. Compute the sorted lift.

**6.2 (inference).** Prove: if a matching of residents to copies is stable in the copies market, then forgetting the indices gives a feasible, stable assignment.

**6.3 (proof or counterexample).** (a) Show that at a feasible assignment a quota-zero program can never be part of a blocking pair. (b) Decide whether "an assignment is stable whenever *some* placement of its incumbents into copies is stable" and "every placement of a stable assignment into copies is stable" are true.

### Solutions

**6.1.** Count the incumbents ranked above each one. $t_3$: none, so $(z,0)$. $t_1$: only $t_3$, so $(z,1)$. $t_2$: $t_3$ and $t_1$ ($t_4$ is not an incumbent and does not count), so $(z,2)$. **Lean:** [`priority_sorted_positions`](../../MathlibExtTest/GameTheory/Matching/SortedAdmissionsRoster.lean#L161).

**6.2.** *Feasible:* distinct residents at $p$ occupy distinct copies among $q_p$, so at most $q_p$ of them. *IR:* a resident's ranking puts every copy of $p$ on the same side of $\varnothing$ as $p$, and copies rank residents as $p$ does, so IR transfers. *No vacancy block:* if $p$ has fewer than $q_p$ residents, some copy of $p$ is empty; if $s$ prefers $p$ to her assignment and $p$ accepts $s$, then $s$ is not at $p$, prefers that empty copy to her copy, and the copy accepts her: a block in the copies market. *No replacement block:* if $p$ prefers $s$ to its incumbent $t$ at copy $(p,i)$, and $s$ prefers $p$ to her assignment, then $s$ prefers $(p,i)$ to her copy and $(p,i)$ prefers $s$ to $t$: again a block. A quota-0 program has no copies, so no block arises from it. **Lean:** [`stable_collapse`](../../MathlibExt/GameTheory/Matching/CollegeAdmissions.lean#L435).

**6.3.** (a) Feasibility gives $|\mu(p)| \le q_p = 0$, so the roster is empty and there is no incumbent to replace. There is no vacancy either: that would require $|\mu(p)| < 0$. (b) The first statement is true: if some placement is stable in copies, the argument of 6.2 applies to it, and forgetting indices recovers the assignment. The second is false: the unsorted placement in the worked example is unstable although the assignment is stable. The library's equivalence is stated for the sorted lift. **Lean:** [`not_blocks_of_quota_zero`](../../MathlibExt/GameTheory/Matching/CollegeAdmissions.lean#L127), [`stable_collapse`](../../MathlibExt/GameTheory/Matching/CollegeAdmissions.lean#L435), [`unsorted_not_stable`](../../MathlibExtTest/GameTheory/Matching/SortedAdmissionsRoster.lean#L181).

---

## Week 7. The rural hospitals theorem

**Statement.** In an admissions market with strict preferences, for any two stable assignments $a$ and $b$: (i) the same residents are matched; (ii) every program fills the same number of seats; (iii) a program below quota in one stable assignment has the identical roster in every stable assignment. The theorem is stated for different stable assignments; nothing assumes they are equal.

**Proof.** (i) The sorted lifts of $a$ and $b$ are stable matchings of copies. The unit-capacity theorem says a resident matched in one stable matching of copies is matched in every one, and forgetting indices preserves whether a resident is matched. (ii) The same unit-capacity theorem, applied on the copies' side, says each copy is occupied in both lifts or in neither. A copy $(p,i)$ of a stable matching of copies is occupied exactly when $i$ is less than the number of residents at $p$. Equal occupied sets therefore force equal roster sizes. (iii) Let $u$ be the resident-optimal stable assignment from Week 6, and suppose $p$ has a vacancy at $a$. Take $s$ at $p$ under $u$. If $s$ were not at $p$ under $a$, then $s$ would strictly prefer $p$ to $a(s)$ (optimality and strictness, with different assignments), $p$ would have a vacancy at $a$, and $p$ accepts $s$ (IR at $u$). Then $(s,p)$ blocks $a$, impossible. So $\text{roster}_u(p) \subseteq \text{roster}_a(p)$, and by (ii) the sizes are equal, so the rosters are equal. By (ii) $p$ also has a vacancy at $b$, so $\text{roster}_b(p) = \text{roster}_u(p) = \text{roster}_a(p)$.

**Worked market.** Start from the Week 4 market with unit quotas: $A: x, y$; $B: y, x$; $x: B, A$; $y: A, B$. Add resident $C$ and program $z$ with two seats. $z$ accepts only $C$, and $C$ accepts only $z$; the other agents find $C$ and $z$ unacceptable.

- Stable assignments: $\{A\text{–}x, B\text{–}y, C\text{–}z\}$ and $\{A\text{–}y, B\text{–}x, C\text{–}z\}$. They are distinct.
- $z$ is below quota (one of two seats) and has exactly $\{C\}$ in both, as (iii) requires.
- $x$ and $y$ are full in both and change residents. Part (iii) therefore cannot be extended to full programs.

**Test values.** Stable assignments: 2. Matched residents: $\{A, B, C\}$ in both. Seats filled: $x{:}1$, $y{:}1$, $z{:}1$ in both.

**Checked problem.** Which part is invariant: the residents, the count, or the roster? [`isSome_assign_iff_of_stable`](../../MathlibExt/GameTheory/Matching/ResponsiveRuralHospitals.lean#L36), [`roster_card_eq_of_stable`](../../MathlibExt/GameTheory/Matching/ResponsiveRuralHospitals.lean#L43) and [`roster_eq_of_stable_of_lt`](../../MathlibExt/GameTheory/Matching/ResponsiveRuralHospitals.lean#L82) give the three separate answers. [`z_roster`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L51) and [`full_rosters_differ`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L56) show the boundary between slack and full programs.

**Sources.** Roth (1986), Lemma 1 and the Theorem; *Handbook of Computational Social Choice*, Theorem 14.5, which states all three conclusions.

### Exercises

**7.1 (trace).** Verify that both listed assignments of the worked market are stable, and show without enumeration that $C$ is at $z$ in every stable assignment.

**7.2 (inference).** In the worked market, derive the equality of seats filled at $z$ in the two stable assignments from the slot-occupancy cutoff, naming which copy is occupied.

**7.3 (proof or counterexample).** Give the full argument that roster equality holds for programs below quota and fails for some full program.

### Solutions

**7.1.** $C$ and $z$ are mutually acceptable and nobody else accepts either. If $C$ were unmatched, $z$ would have a vacancy, so $(C,z)$ would block. Hence $C$ is at $z$ in every stable assignment. For the first assignment, every pair among $A, B, x, y$ is the Week 4 straight analysis: no applicant wants another program. For the second, the crossed analysis: no program wants another applicant. Pairs involving $C$ or $z$ with others are not acceptable edges. **Lean:** [`a_stable`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L48), [`b_stable`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L49), [`z_roster`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L51), [`roster_eq_of_stable_of_lt`](../../MathlibExt/GameTheory/Matching/ResponsiveRuralHospitals.lean#L82).

**7.2.** $z$ has copies $(z,0), (z,1)$. In both stable matchings of copies, $C$ occupies $(z,0)$ and $(z,1)$ is empty; the cutoff says $(z,i)$ is occupied iff $i < |\text{roster}(z)|$, so $|\text{roster}(z)| = 1$ in both. **Lean:** [`slack_copy_status`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L78).

**7.3.** The general proof is part (iii) above. For the counterexample, $x$ holds $A$ in the first stable assignment and $B$ in the second while full in both; the hypothesis "below quota" is necessary. **Lean:** [`roster_eq_of_stable_of_lt`](../../MathlibExt/GameTheory/Matching/ResponsiveRuralHospitals.lean#L82), [`full_rosters_differ`](../../MathlibExtTest/GameTheory/Matching/ResponsiveRuralHospitals.lean#L56).

---

## Week 8. Incentives

**Definitions.** A *mechanism* maps every reported profile of complete strict preferences to a perfect matching. It is *stable* if its output is stable for the reported profile. Truth-telling is *dominant* for an agent if, for every true profile, every report of the others, and every alternative report of that agent, the outcome under truth is weakly better **according to the agent's true preference**. The mechanism is *strategy-proof* if truth is dominant for every agent. Only the agent's own report changes; changing others' preferences is a different question.

**Roth's market.** Three applicants and three programs.

- $m_1: w_2, w_1, w_3$; $m_2: w_1, w_2, w_3$; $m_3: w_1, w_2, w_3$.
- $w_1: m_1, m_3, m_2$; $w_2: m_3, m_1, m_2$; $w_3: m_1, m_2, m_3$.

Its stable matchings are exactly $X = \{m_1w_2, m_2w_3, m_3w_1\}$ and $Y = \{m_1w_1, m_2w_3, m_3w_2\}$. If $m_1$ reports $w_2, w_3, w_1$, the only stable matching is $X$. If $w_1$ reports $m_1, m_2, m_3$, the only stable matching is $Y$.

**Roth's impossibility, argued.** Let $h$ be any stable mechanism. At the true profile, $h$ picks $X$ or $Y$. If $h$ picks $Y$, $m_1$ reports $w_2, w_3, w_1$, forcing $X$, and gets $w_2$, which he truly prefers to $w_1$. If $h$ picks $X$, $w_1$ reports $m_1, m_2, m_3$, forcing $Y$, and gets $m_1$, which she truly prefers to $m_3$. Either way someone gains, so no stable mechanism is strategy-proof on this domain. Which agent manipulates depends on $h$; that some agent can always gain is what the argument guarantees.

**The positive side.** If a mechanism always returns the applicant-optimal stable matching, truth is dominant for every applicant (Roth 1982, Theorem 5). Deferred acceptance is such a mechanism. The same mechanism is not strategy-proof for programs: in Roth's market, applicant-proposing DA gives $X$, and $w_1$ gains by the misreport above.

**Boundaries.** With one agent on each side there is one matching, so every mechanism is stable and strategy-proof. With two on each side and complete strict lists, applicant-proposing DA is strategy-proof on both sides (see the Week 8 proof link). The impossibility is proved for mechanisms defined on all three-by-three profiles; a statement for "every market size" would be false. "No stable strategy-proof rule defined for all market sizes" follows by restricting such a rule to size three.

**Truncation.** When agents may declare partners unacceptable, receivers can gain under proposer-optimal DA by truncating (Week 4, Exercise 4.3). That needs the outside-option domain; it is not part of the complete-list theorem.

**Checked problem.** May an applicant benefit from any full strict report? [`orderDAMechanism_truthful`](../../CSLibExt/Algorithms/Lean/Matching/DeferredAcceptanceIncentives.lean#L41) compares the actual two algorithm outputs. [`not_exists_stable_strategyProof`](../../MathlibExt/GameTheory/Matching/StableMechanism.lean#L271) rules out every two-sided truthful stable selector on the full 3×3 report domain, whereas [`orderDAMechanism_two_strategyProof`](../../CSLibExt/Algorithms/Lean/Matching/TwoAgentIncentives.lean#L56) proves the positive 2×2 boundary for proposer DA. For responsive admissions the result holds for the named resident algorithm with a fixed set of possible pairs: [`residentDA_truthful`](../../MathlibExt/GameTheory/Matching/Contracts/AdmissionsIncentives.lean#L139).

**Sources.** Roth (1982, *Mathematics of Operations Research*), §§4–5, Theorems 3 and 5, and Theorem 6 for weak Pareto optimality.

### Exercises

**8.1 (trace).** Run applicant-proposing and program-proposing DA on Roth's market. Then run program-proposing DA after $m_1$'s misreport.

**8.2 (inference).** Prove that $X$ and $Y$ are the only stable matchings of Roth's market, and that $X$ is the only one after $m_1$'s misreport.

**8.3 (proof or counterexample).** (a) Decide whether the applicant-optimal stable mechanism is strategy-proof for programs. (b) Prove weak Pareto optimality for applicants in Roth's market directly: no perfect matching gives every applicant a strictly better partner than $X$.

### Solutions

**8.1.** Applicants propose: $m_1 \to w_2$, $m_2 \to w_1$, $m_3 \to w_1$ ($w_1$ prefers $m_3$, rejects $m_2$), $m_2 \to w_2$ ($w_2$ prefers $m_1$, rejects $m_2$), $m_2 \to w_3$. Output $X$. Programs propose: $w_1 \to m_1$, $w_2 \to m_3$, $w_3 \to m_1$ ($m_1$ prefers $w_1$, rejects $w_3$), $w_3 \to m_2$. Output $Y$. After $m_1$ reports $w_2, w_3, w_1$: $w_1 \to m_1$, $w_2 \to m_3$, $w_3 \to m_1$ (now $m_1$ prefers $w_3$ and rejects $w_1$), $w_1 \to m_3$ ($m_3$ prefers $w_1$, rejects $w_2$), $w_2 \to m_1$ ($m_1$ prefers $w_2$, rejects $w_3$), $w_3 \to m_2$. Output $X$. **Lean:** [`applicant_proposing`](../../CSLibExtTest/Algorithms/Lean/Matching/IncentiveExercises.lean#L112), [`program_proposing`](../../CSLibExtTest/Algorithms/Lean/Matching/IncentiveExercises.lean#L117), [`program_proposing_after_misreport`](../../CSLibExtTest/Algorithms/Lean/Matching/IncentiveExercises.lean#L122).

**8.2.** There are six perfect matchings. Write a matching as the programs of $m_1, m_2, m_3$. **Lean:** [`roth_isStable_iff`](../../MathlibExt/GameTheory/Matching/StableMechanism.lean#L210), [`roth_isStable_manMisreport_iff`](../../MathlibExt/GameTheory/Matching/StableMechanism.lean#L225).
- $(w_1, w_2, w_3)$: $m_3$ and $w_2$ block ($m_3$ prefers $w_2$ to $w_3$; $w_2$ prefers $m_3$ to $m_2$).
- $(w_1, w_3, w_2)$ $= Y$: $m_1$ wants only $w_2$, who prefers her partner $m_3$; $m_2$ wants $w_1, w_2$, who rank him last; $m_3$ wants $w_1$, who prefers $m_1$. Stable.
- $(w_2, w_1, w_3)$: $m_3$ and $w_1$ block.
- $(w_2, w_3, w_1)$ $= X$: $m_1$ has his first choice; $m_2$ wants $w_1$ (prefers $m_3$) or $w_2$ (prefers $m_1$); $m_3$ has his first choice. Stable.
- $(w_3, w_1, w_2)$: $m_1$ and $w_1$ block.
- $(w_3, w_2, w_1)$: $m_1$ and $w_1$ block.

After the misreport, $m_1$ ranks $w_2 \succ w_3 \succ w_1$. Recheck each matching. $Y$: $m_1$ now prefers $w_3$ to $w_1$, and $w_3$ prefers $m_1$ to her partner $m_2$, so $(m_1, w_3)$ blocks. $(w_1, w_2, w_3)$ and $(w_2, w_1, w_3)$ keep their blocks by $(m_3, w_2)$ and $(m_3, w_1)$, which do not involve $m_1$'s list. $(w_3, w_1, w_2)$ is still blocked by $(m_3, w_1)$: $m_3$ prefers $w_1$ to $w_2$, and $w_1$ prefers $m_3$ to $m_2$. $(w_3, w_2, w_1)$ is now blocked by $(m_1, w_2)$: $m_1$ reports $w_2$ above $w_3$, and $w_2$ prefers $m_1$ to $m_2$. $X$ remains stable: $m_1$ and $m_3$ still hold their first choices and $m_2$'s two candidates still refuse him.

**8.3.** (a) No: under applicant-proposing DA the outcome is $X$, where $w_1$ has $m_3$; reporting $m_1, m_2, m_3$ forces $Y$ and gives her $m_1$, whom she truly prefers. (b) In $X$, $m_1$ and $m_3$ already have first choices, so they cannot strictly improve. The claim holds trivially. **Lean:** [`w₁_gains`](../../CSLibExtTest/Algorithms/Lean/Matching/IncentiveExercises.lean#L174), [`weak_pareto_direct`](../../CSLibExtTest/Algorithms/Lean/Matching/IncentiveExercises.lean#L195).

---

## Week 9. Endowed housing and top trading cycles

**Model.** A finite nonempty set of agents; each owns exactly one house, and distinct agents own distinct houses (a bijective endowment). Each agent strictly ranks all houses. An allocation is a bijection from agents to houses. Nobody pays anybody.

**Gale's top trading cycles (TTC).** In each round, every remaining agent points to the owner of its favorite house among those still present (possibly itself). Following pointers inside a finite set always reaches a cycle. Every agent on a cycle receives the house of the agent it points to and leaves. Repeat with the agents who remain.

**Worked market.** Agents $1, \dots, 6$; agent $i$ owns $h_i$. Rankings, best first:

- $1: h_2, h_1, h_3, h_4, h_5, h_6$
- $2: h_1, h_2, h_3, h_4, h_5, h_6$
- $3: h_3, h_1, h_2, h_4, h_5, h_6$
- $4: h_1, h_5, h_4, h_2, h_3, h_6$
- $5: h_2, h_4, h_5, h_1, h_3, h_6$
- $6: h_1, h_2, h_4, h_5, h_6, h_3$

| Round | Remaining | Pointers | Cycles removed |
|---|---|---|---|
| 1 | $\{1,\dots,6\}$ | $1\to2$, $2\to1$, $3\to3$, $4\to1$, $5\to2$, $6\to1$ | $\{1,2\}$ and the self-cycle $\{3\}$ |
| 2 | $\{4,5,6\}$ | $4\to5$, $5\to4$, $6\to4$ | $\{4,5\}$ |
| 3 | $\{6\}$ | $6\to6$ | $\{6\}$ |

Allocation: $1{:}h_2$, $2{:}h_1$, $3{:}h_3$, $4{:}h_5$, $5{:}h_4$, $6{:}h_6$. Two cycles leave simultaneously in round 1, one of them a self-cycle. Agent 4 is in no initial cycle: it points at agent 1, who leaves without it, and after recomputing pointers it trades with 5 in round 2. Agent 6 exits in round 3 with its fifth choice.

**Test values.** Rounds: 3, at most the number of agents (6). Agents leaving per round: 3, 2, 1.

**Checked problem.** Follow an entrant who points into somebody else’s first-round cycle. [`actual_trades`](../../MathlibExtTest/GameTheory/Matching/TradingCycleCore.lean#L90) computes a full two-round allocation. [`ttcRounds_le`](../../MathlibExt/GameTheory/Matching/TopTradingCycles.lean#L336) proves a round bound for every finite nonempty market; [`ttcRound_ttcTrade`](../../MathlibExt/GameTheory/Matching/TopTradingCycles.lean#L422) identifies which donors leave together. For the six-agent market above the complete allocation is checked, with all three exit rounds proved in the same file: [`allocation`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L220).

**Sources.** Shapley and Scarf (1974), §§2 and 6 (TTC attributed to Gale); Roth (1982, *Economics Letters*), §3; *Handbook of Computational Social Choice*, §14.3.2 and Example 14.13.

### Exercises

**9.1 (trace).** Remove agents 1, 2 and 3 after round 1 and recompute the pointers of 4, 5 and 6 from scratch, without reusing their round-1 pointers.

**9.2 (inference).** Prove that every round removes at least one agent, so TTC ends within as many rounds as there are agents.

**9.3 (proof or counterexample).** Decide each claim. (a) Every agent on a round-1 cycle receives its overall favorite house. (b) Every agent receives one of its top two houses. (c) An agent pointing at a cycle leaves with that cycle.

### Solutions

**9.1.** Present houses: $h_4, h_5, h_6$. Agent 4 ranks $h_5$ highest among them, so it points to 5. Agent 5 ranks $h_4$ highest, so it points to 4. Agent 6 ranks $h_4$ highest among them, so it points to 4. The only cycle is $\{4,5\}$. **Lean:** [`own1_3`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L116), [`own1_4`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L117), [`own1_5`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L118), [`cycles1`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L132).

**9.2.** Let $R$ be the nonempty set of remaining agents; the pointer map sends $R$ into $R$. Starting anywhere and following pointers, some agent repeats within $|R|+1$ steps because $R$ is finite; the agents between the two visits form a cycle, which is removed. So the remaining set strictly shrinks while nonempty, and after at most $|A|$ rounds it is empty. **Lean:** [`ttcRemaining_succ_ssubset`](../../MathlibExt/GameTheory/Matching/TopTradingCycles.lean#L275), [`ttcRounds_le`](../../MathlibExt/GameTheory/Matching/TopTradingCycles.lean#L336).

**9.3.** (a) True: in round 1 all houses are present, so each agent points to the owner of its overall favorite, and a cycle member receives that house. (b) False: agent 6 receives its fifth choice. (c) False: agent 4 points at agent 1 in round 1 but leaves in round 2. **Lean:** [`ttcAllocation_best_of_mem_topCycleAgents_zero`](../../MathlibExt/GameTheory/Matching/HousingRoundGuarantees.lean#L22), [`agent5_fifth_choice`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L261), [`pointer_into_cycle_leaves_later`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L267).

---

## Week 10. Cores and incentives in housing

**Two blocking notions.** A **nonempty** coalition $S$ may trade only the houses its members **originally owned**, by a permutation of $S$; it cannot reassign the houses its members currently hold. $S$ *strictly blocks* allocation $x$ if some such trade makes every member strictly better off. $S$ *weakly blocks* $x$ if some such trade makes every member weakly better off and at least one strictly better off, with one permutation realizing both. The *weak core* (Shapley and Scarf's core) contains the allocations no coalition strictly blocks; the *strict core* contains those no coalition weakly blocks. Both [`StrictlyBlocks`](../../MathlibExt/GameTheory/Matching/HousingMarket.lean#L57) and [`WeaklyBlocks`](../../MathlibExt/GameTheory/Matching/HousingMarket.lean#L49) require a nonempty coalition. Otherwise “every member strictly improves” would hold vacuously for the empty coalition. Every strict-core allocation is in the weak core; the converse fails.

**Separating example (proved in the library).** Agents $0, 1, 2$, agent $i$ owning house $i$, with rankings $1,0,2$; $0,2,1$; $0,1,2$. Allocation $(1,2,0)$ (agent 0 gets house 1, and so on) is in the weak core but not the strict core: $\{0,1\}$ swaps original houses, keeping agent 0 at house 1 and moving agent 1 from house 2 up to house 0.

**TTC is in the strict core.** Let $t(i)$ be the round in which $i$ leaves. Suppose a nonempty coalition $S$ weakly blocks the TTC allocation by permutation $\sigma$, so member $i$ receives the original house of $\sigma(i)$. If $i$ receives the same house as under TTC, then $\sigma(i)$ is $i$'s TTC trading partner and $t(\sigma(i)) = t(i)$. If $i$ strictly prefers the house of $\sigma(i)$, then $\sigma(i)$ must have left strictly before $i$: $i$ received its favorite among the houses present in round $t(i)$, so any house it strictly prefers was gone by then. Hence $t(\sigma(i)) \le t(i)$ for all $i \in S$, with strict inequality for at least one member. Summing over $S$ gives $\sum_{i \in S} t(\sigma(i)) < \sum_{i \in S} t(i)$, but $\sigma$ permutes $S$, so the two sums are equal. Contradiction. In particular TTC is in the weak core. With strict preferences the strict core is exactly the TTC allocation (Roth and Postlewaite 1977, Theorem 2); in the Week 9 market an enumeration of all 720 allocations finds exactly one strict-core allocation, the TTC allocation.

**TTC is strategy-proof.** Fix arbitrary endowments, an agent $i$, the others' reports, $i$'s true strict ranking and any other strict report. Let $t$ be $i$'s truthful exit round and $R_t$ the agents present at its start; truthfully, $i$ receives its favorite house among those of $R_t$.

1. *Chains into $i$ persist.* Under truthful play, any agent whose pointer chain reaches $i$ in some round $k < t$ stays in that chain through round $t$: such agents are on no cycle (a cycle through them would pass through $i$, which leaves only at $t$), their targets stay present, and each keeps pointing to its favorite present house. So they are all still present at round $t$.
2. *Before $i$ first leaves in either execution, rounds coincide.* Induct from the same initial set. At any common round at which neither execution removes $i$, every other agent has the same pointer, so the cycles removed are identical. Thus the remaining sets agree at the start of the earlier of the two exit rounds.
3. *Where $i$ can leave.* If under the misreport $i$ leaves in round $r < t$, it receives the house of an agent $z$ on its cycle; the chain from $z$ returns to $i$ using truthful pointers of others in round $r$, so by step 1, $z$ is present at round $t$ of the truthful run and $z$'s house is among those of $R_t$. If $i$ leaves at round $r \ge t$, the remaining set at round $t$ equals $R_t$ by step 2, and $i$ receives a house of an agent present at $r$, again among those of $R_t$.

Either way $i$ receives a house from $R_t$'s houses, and truthfully it receives its favorite among them. No report helps. A house that $i$ prefers but that left before round $t$ is unavailable to every report of $i$.

**Checked problem.** Which houses may a coalition trade? [`ttcAllocation_mem_strictCore`](../../MathlibExt/GameTheory/Matching/TradingCycleCore.lean#L40) forbids weak blocking with one strict gain; [`ttcAllocation_mem_weakCore`](../../MathlibExt/GameTheory/Matching/TradingCycleCore.lean#L55) forbids all-strict improvement. [`ttcAllocation_strategyproof`](../../MathlibExt/GameTheory/Matching/TradingCycleStrategyproof.lean#L274) compares arbitrary actual reports; the [incentive exercise](../../MathlibExtTest/GameTheory/Matching/TradingCycleStrategyproof.lean) shows a lie can hurt even though it cannot help. The strict core contains no other allocation. See [`eq_ttcAllocation_of_mem_strictCore`](../../MathlibExt/GameTheory/Matching/UniqueTradingCycleCore.lean#L33).

**Sources.** Shapley and Scarf (1974), §2, p. 25 (core) and §6; Roth and Postlewaite (1977), Theorem 2; Roth (1982, *Economics Letters*), §§3–4, unnumbered Theorem; *Handbook of Computational Social Choice*, §14.3.1, p. 347, and Theorem 14.16.

### Exercises

**10.1 (trace).** Two agents, each preferring the other's house to its own. Show that the endowment allocation is individually rational but blocked, and identify the blocking coalition. Then verify by hand the library's separating example.

**10.2 (inference).** In the Week 9 market, can coalition $\{4, 6\}$ block the TTC allocation? A student argues that $\{4,6\}$ can give agent 6 house $h_5$ because agent 4 currently holds it. Find the error.

**10.3 (proof or counterexample).** In the Week 9 market, show that agent 6 cannot obtain any of $h_1, h_2, h_4, h_5$ by any report, and explain the reason in terms of the strategy-proofness proof.

### Solutions

**10.1.** Endowment allocation: each keeps its own house, so neither prefers its endowment to its assignment, which is individual rationality. The coalition of both agents swaps original houses and both strictly improve: it strictly blocks, and also weakly blocks. For the library example, check coalition $\{0,1\}$ with the swap: agent 0 gets house 1, as in $(1,2,0)$; agent 1 gets house 0, which it ranks first, above its assigned house 2. That is a weak block. No nonempty coalition strictly blocks: agents 0 and 2 already hold their first choices and cannot strictly improve. That leaves only $\{1\}$, which owns house 1, ranked last by agent 1. **Lean:** [`two_agent_summary`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L311), [`library_separation`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L321).

**10.2.** $\{4,6\}$ may trade only original houses $h_4$ and $h_6$. The trades are: keep endowments (agent 4 gets $h_4$, worse than $h_5$) or swap (agent 6 gets $h_4$, which it prefers to $h_6$, but agent 4 gets $h_6$, worse than $h_5$). Neither weakly blocks. The student's error is to let the coalition reassign current holdings: $h_5$ belongs to agent 5's endowment, not to the coalition. **Lean:** [`coalition_houses`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L330), [`coalition_no_weak_block`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L340).

**10.3.** Truthfully agent 6 exits in round 3 with $R_3 = \{6\}$. Houses $h_1, h_2$ leave in round 1 and $h_4, h_5$ in round 2, and in those rounds no chain from the departing agents' trading partners runs through agent 6: agents 1, 2, 3 point among themselves in round 1, and agents 4, 5 point to each other in round 2. By the proof, any house agent 6 receives belongs to an agent present at round 3, which is only agent 6. A direct check of all 720 reports of agent 6 confirms it always receives $h_6$. **Lean:** [`agent5_not_h1_h2_h4_h5`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L368), [`agent5_always_h6`](../../MathlibExtTest/GameTheory/Matching/SixHouseTrades.lean#L399).

---

## Week 11. Choosing contracts

**Model.** A finite set $X$ of contracts. Each contract names one doctor and one hospital; a pair may have several contracts (for instance different terms). Each doctor strictly ranks its own contracts and the outside option of remaining unmatched. From a menu the doctor chooses its favorite offered contract ranked above $\varnothing$. If the menu is empty or none of its contracts is acceptable to that doctor, the doctor chooses nothing ([`doctorChoice_eq_none_iff`](../../MathlibExt/GameTheory/Matching/Contracts/Basic.lean#L258)). Each hospital $h$ has a choice function $C_h$: from any set of contracts naming $h$ it chooses a subset with **at most one contract per doctor**. The rejected set is $R_h(Y) = Y \setminus C_h(Y)$. There are no transfers or money in the model; terms are just labels on contracts.

**Three conditions.** For all $S \subseteq T$:

- *Substitutes:* $C(T) \cap S \subseteq C(S)$. Equivalently $R(S) \subseteq R(T)$: a contract rejected from a small menu stays rejected from a larger one.
- *Irrelevance of rejected contracts (IRC):* if $C(T) \subseteq S \subseteq T$ then $C(S) = C(T)$. Removing rejected contracts changes nothing.
- *Law of aggregate demand (LAD):* $|C(S)| \le |C(T)|$.

When choice comes from a strict ranking of feasible sets, IRC is automatic. When choice functions are the primitive, Aygün and Sönmez (2013, pp. 2050–51) point out that the results of Hatfield and Milgrom require IRC in addition to substitutes. Substitutes and LAD together imply IRC (Exercise 11.2).

**Worked examples.**

- *Unit-demand substitution.* $h$ wants one contract and ranks $a \succ b$. $C(\{b\}) = \{b\}$, $C(\{a,b\}) = \{a\}$. Chosen sets are not monotone ($b$ drops out when $a$ arrives), yet substitutes holds: $R(\{b\}) = \varnothing \subseteq \{b\} = R(\{a,b\})$.
- *Complements.* $h$ wants $a$ and $b$ only together: $C(\{a,b\}) = \{a,b\}$, $C(\{a\}) = C(\{b\}) = \varnothing$. Substitutes fails: $a \in C(\{a,b\}) \cap \{a\}$ but $a \notin C(\{a\})$.
- *Responsive top-$q$.* $h$ ranks each acceptable contract once, with distinct doctors, and $\varnothing$, and chooses the $q$ best acceptable contracts available (all acceptable ones if fewer). It satisfies substitutes, IRC and LAD, including $q = 0$ where $C \equiv \varnothing$ (Exercise 11.3).
- *Rival contracts of one doctor.* If $h$ ranks two contracts $d_1^{\text{hi}} \succ d_1^{\text{lo}}$ of the same doctor at the top and takes the top 2 by contract, it chooses both, violating "at most one contract per doctor". Top-$q$ by contract is not automatically feasible; a responsive rule must be defined over doctors or filter to one contract per doctor first.

**Checked problem.** Compare the choices, not just their sizes. [`Substitutes`](../../MathlibExt/GameTheory/Matching/Contracts/Basic.lean#L218) means rejection is monotone, as proved by [`substitutes_iff_rejectH_mono`](../../MathlibExt/GameTheory/Matching/Contracts/Basic.lean#L363). [`card_responsiveChoice`](../../MathlibExt/GameTheory/Matching/ResponsiveChoice.lean#L67), [`responsiveChoice_irc`](../../MathlibExt/GameTheory/Matching/ResponsiveChoice.lean#L116) and [`responsiveChoice_lad`](../../MathlibExt/GameTheory/Matching/ResponsiveChoice.lean#L108) establish the responsive rules. [`chosen_not_monotone`](../../MathlibExtTest/GameTheory/Matching/ResponsiveChoice.lean#L55) refutes ordinary monotonicity.

**Sources.** Hatfield and Milgrom (2005), §I, pp. 916–918, and §III, p. 923 (definition of aggregate demand); Aygün and Sönmez (2013), pp. 2050–51.

### Exercises

**11.1 (trace).** For unit demand with $a \succ b$, tabulate $C$ and $R$ on all four subsets of $\{a,b\}$ and check substitutes, IRC and LAD.

**11.2 (inference).** Prove that substitutes is equivalent to monotone rejection, and that substitutes and LAD imply IRC.

**11.3 (proof or counterexample).** (a) For a ranking with no repetitions, prove that responsive top-$q$ choice satisfies all three conditions, including $q = 0$. (b) Show that the choice function $C(\{a\}) = \{a\}$, $C(\{b\}) = \{b\}$, $C(\{a,b\}) = \varnothing$ satisfies substitutes but neither IRC nor LAD.

### Solutions

**11.1.** **Lean:** [`ex11_1_table`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L47), [`ex11_1_conditions`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L55).

| $Y$ | $C(Y)$ | $R(Y)$ |
|---|---|---|
| $\varnothing$ | $\varnothing$ | $\varnothing$ |
| $\{a\}$ | $\{a\}$ | $\varnothing$ |
| $\{b\}$ | $\{b\}$ | $\varnothing$ |
| $\{a,b\}$ | $\{a\}$ | $\{b\}$ |

$R$ is monotone in $Y$, so substitutes holds. IRC: the only nontrivial instance is $C(\{a,b\}) = \{a\} \subseteq \{a\} \subseteq \{a,b\}$, and $C(\{a\}) = \{a\}$. LAD: sizes are 0, 1, 1, 1, nondecreasing along inclusions.

**11.2.** If $C(T) \cap S \subseteq C(S)$ and $x \in R(S) = S \setminus C(S)$, then $x \notin C(T)$ (else $x \in C(T) \cap S \subseteq C(S)$), so $x \in R(T)$. Conversely, if $R(S) \subseteq R(T)$ and $x \in C(T) \cap S$, then $x \notin R(T)$, so $x \notin R(S)$, so $x \in C(S)$. For IRC, let $C(T) \subseteq S \subseteq T$. Substitutes gives $C(T) = C(T) \cap S \subseteq C(S)$. LAD gives $|C(S)| \le |C(T)|$. Inclusion gives the opposite cardinality inequality, so these finite sets have equal cardinality. A finite subset with the same cardinality as its superset is the whole superset: $C(S) = C(T)$. **Lean:** [`substitutes_iff_reject_mono`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L68), [`irc_of_substitutes_of_lad`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L80).

**11.3.** (a) Write $A(Y)$ for the acceptable contracts in $Y$, and $C(Y)$ for the $\min(q, |A(Y)|)$ best of them. *Substitutes:* if $x \in C(T) \cap S$, fewer than $q$ contracts of $T$ beat $x$, hence fewer than $q$ of $S$ do, and $x$ is acceptable, so $x \in C(S)$. *LAD:* $A(S) \subseteq A(T)$, so $\min(q,|A(S)|) \le \min(q,|A(T)|)$. *IRC:* by 11.2. With $q = 0$ every choice is empty and all three hold trivially. The no-repetitions hypothesis matters for aggregate demand: with list $[a,a,b,c]$ and quota two, $\{b,c\}$ yields $\{b,c\}$, but $\{a,b,c\}$ yields only $\{a\}$. Both occurrences of $a$ count before the chosen entries are made into a set. (b) Substitutes: the only pairs with $S \subsetneq T$ and nonempty $C(T) \cap S$ have $T$ a singleton, where it holds; for $T = \{a,b\}$, $C(T) = \varnothing$. IRC fails: $C(\{a,b\}) = \varnothing \subseteq \{a\} \subseteq \{a,b\}$ but $C(\{a\}) = \{a\}$. LAD fails: $|C(\{a\})| = 1 > 0 = |C(\{a,b\})|$. **Lean:** [`topQ_substitutes`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L163), [`topQ_lad`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L176), [`topQ_irc`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L184), [`topQ_zero`](../../MathlibExt/GameTheory/Matching/Contracts/Choice.lean#L187), [`ex11_3b_table`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L109), [`ex11_3b`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L114).

---

## Week 12. Generalized deferred acceptance and its guarantees

**Stability with contracts (Hatfield and Milgrom).** An allocation $Y \subseteq X$ is stable if each doctor and each hospital would choose exactly its part of $Y$ from $Y$, and no hospital $h$ and set $Z \ne C_h(Y)$ satisfy $Z = C_h(Y \cup Z)$ with every contract of $Z$ chosen by its doctor from $Y \cup Z$. Blocking is by a hospital and a bundle of contracts, not only by a pair.

**Two update orders.** Write $U(B)=X\setminus R_H(B)$ and $V(A)=X\setminus R_D(A)$ for the new doctor and hospital menus. The library’s simultaneous operator is $F(A,B)=(U(B),V(A))$. Hatfield and Milgrom (2005), §II.A, equations (8)–(9), use the new doctor menu immediately: $(U(B),V(U(B)))$. The rounds can differ, but both rules have the same fixed-point equations $A=U(B)$ and $B=V(A)$. Order pairs by inclusion of doctor menus and reverse inclusion of hospital menus. With hospital substitutes, the two iterations from $(X,\varnothing)$ reach the same doctor-optimal endpoint, and from $(\varnothing,X)$ the same hospital-optimal endpoint. The $2|X|$ bound for the simultaneous operator counts paired menu updates, not individual offers.

**Guarantees, with their assumptions.**

- Theorem 1: a fixed point's intersection $X_D \cap X_H$ is a stable allocation, and every stable allocation arises this way, in the published model where hospitals choose from preferences.
- Theorem 3 (substitutes): the fixed points form a nonempty lattice; finite extremal iteration finds the ends. No LAD is needed for existence.
- Theorem 4 (substitutes): there is a doctor-optimal stable allocation, and it is the hospital-pessimal one (opposition at the endpoints).
- Theorem 8 (substitutes and LAD): every doctor is employed in all stable allocations or in none, and each hospital signs the same number of contracts in all of them.
- Theorems 10 and 11 (substitutes and LAD): doctor-offering generalized DA makes truth-telling dominant for doctors.

When choice functions are primitive, IRC is an explicit baseline assumption for the fixed-point correspondence and the substitutes-only results (Aygün and Sönmez 2013). Under substitutes and aggregate demand, it follows from those two conditions (Exercise 11.2).

**Worked example.** Doctors $d_1, d_2$; hospitals $h_1, h_2$. Contracts: $x_1$ ($d_1, h_1$, low terms), $x_1'$ ($d_1, h_1$, high terms), $x_2$ ($d_2, h_1$), $y_2$ ($d_2, h_2$). $d_1: x_1' \succ x_1 \succ \varnothing$; $d_2: x_2 \succ y_2 \succ \varnothing$. $h_1$ has unit demand with $x_1 \succ x_2 \succ x_1' \succ \varnothing$; $h_2: y_2 \succ \varnothing$.

Cumulative offers: $d_1$ offers $x_1'$, $d_2$ offers $x_2$; $h_1$ holds $x_2$ and rejects $x_1'$. $d_1$ offers $x_1$; from $\{x_1', x_2, x_1\}$, $h_1$ chooses $x_1$ and rejects $x_2$. $d_2$ offers $y_2$; $h_2$ holds it. Outcome $\{x_1, y_2\}$; it is the unique stable allocation. The same pair $(d_1,h_1)$ had two contracts, and the one signed is the one $d_1$ ranked second.

**Failure without IRC.** Doctors $d_1,d_2$ each have one contract, $a,b$ respectively, and each strictly prefers that contract to unemployment. The hospital’s choice is $C(\{a\}) = \{a\}$, $C(\{b\}) = \{b\}$, $C(\{a,b\}) = \varnothing$ (Exercise 11.3(b)). Both doctors offer; the hospital chooses nothing; nobody has another contract. The fixed point is $(X_D, X_H) = (\varnothing, \{a,b\})$ with empty intersection, and the empty allocation is blocked by $Z = \{a\}$. So "fixed point implies stable" fails, although $\{a\}$ and $\{b\}$ are both stable.

**Substitutes and IRC without LAD.** Use one hospital with the choice rule of $h_1$ in Hatfield and Milgrom (2005), p. 924. Doctors $d_a,d_b,d_c$ have sole contracts $a,b,c$ respectively, and each strictly prefers its own contract to unemployment. $C(S) = \{c\}$ if $c \in S$, otherwise $S \cap \{a,b\}$. Substitutes: $R(S) = S \setminus \{c\}$ if $c \in S$ and $\varnothing$ otherwise, monotone in $S$. IRC: if $c \in T$, $C(T) = \{c\} \subseteq S$ forces $C(S) = \{c\}$; if $c \notin T$, $C(T) = T$ forces $S = T$. LAD fails: $|C(\{a,b\})| = 2 > 1 = |C(\{a,b,c\})|$. The unique stable allocation is $\{c\}$; $\{a,b\}$ is blocked by $Z = \{c\}$. This example says nothing about whether strategy-proofness fails here; do not infer it.

**Admissions as contracts.** Use one possible contract per resident–program pair. A student lists only acceptable colleges, and a college rejects unacceptable students; hence any assigned pair is mutually acceptable. Responsive top-$q$ choice satisfies substitutes, IRC and LAD (Week 11), so Theorems 8, 10 and 11 apply: resident-proposing DA makes truth dominant for residents with arbitrary strict lists. No claim is made for coalitions of programs.

**Checked problem.** Do both starting menus lead to stable outcomes? [`isStable_iff_exists_fixed`](../../MathlibExt/GameTheory/Matching/Contracts/Stability.lean#L285), [`doctorOffers_isGreatest`](../../MathlibExt/GameTheory/Matching/Contracts/Stability.lean#L356) and [`doctorOptimal_spec`](../../MathlibExt/GameTheory/Matching/Contracts/Stability.lean#L444) connect the finite iteration to economic blocking and opposing choices. Under aggregate demand as well, [`card_choose_eq_of_isStable`](../../MathlibExt/GameTheory/Matching/Contracts/RuralHospitals.lean#L165) compares arbitrary stable allocations hospital by hospital; [`doctorChoice_isSome_iff_of_isStable`](../../MathlibExt/GameTheory/Matching/Contracts/RuralHospitals.lean#L135) gives the matched-doctor invariant. The [demand and manipulation counterexamples](../../MathlibExtTest/GameTheory/Matching/Contracts/IncentivesTests.lean) show precisely what can fail when aggregate demand is dropped. The [multi-term and complementary examples](../../MathlibExtTest/GameTheory/Matching/Contracts.lean) distinguish true substitutes from bundles that require complements. Under substitutes and aggregate demand, comparing both possible contracts using the true report leaves the doctor with the truthful choice. See [`doctorChoice_doctorOptimal_union`](../../MathlibExt/GameTheory/Matching/Contracts/Incentives.lean#L339). In the responsive-admissions contract market, the doctor-optimal contract set is the graph of the resident-proposing DA outcome. See [`doctorOptimal_eq_graph_residentDA`](../../MathlibExt/GameTheory/Matching/Contracts/Admissions.lean#L769). A one-seat counterexample shows why outcomes must be evaluated with the true, not reported, order: [`ex_reported_order_prefers_misreport`](../../MathlibExtTest/GameTheory/Matching/ResidentTruthfulness.lean#L78).

**Sources.** Hatfield and Milgrom (2005), §I.B and §§II–III, Theorems 1, 3, 4, 8, 10 and 11; Aygün and Sönmez (2013), pp. 2050–51.

### Exercises

**12.1 (trace).** Rerun the worked example with $d_2$ making the first offer. Is the outcome the same?

**12.2 (inference).** Prove that under substitutes $F$ is monotone in the stated order.

**12.3 (proof or counterexample).** For the no-LAD example, assume all three doctors accept their sole contracts. List all subsets of $\{a,b,c\}$ and classify each allocation as not IR, blocked (name a blocking $Z$), or stable.

### Solutions

**12.1.** $d_2$ offers $x_2$ (held). $d_1$ offers $x_1'$; $h_1$ keeps $x_2$. $d_1$ offers $x_1$; $h_1$ chooses $x_1$, rejecting $x_2$. $d_2$ offers $y_2$. Outcome $\{x_1, y_2\}$, the same. **Lean:** [`fourContract_step_trace`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L147), [`fourContract_printed_order`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L187), [`ex12_1`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L195).

**12.2.** Suppose $X_D \subseteq X_D'$ and $X_H \supseteq X_H'$. Substitutes for hospitals gives $R_H(X_H') \subseteq R_H(X_H)$, so $X \setminus R_H(X_H) \subseteq X \setminus R_H(X_H')$: the new doctor menu grows. Substitutes for doctors (unit demand from a strict ranking satisfies it) gives $R_D(X_D) \subseteq R_D(X_D')$, so $X \setminus R_D(X_D) \supseteq X \setminus R_D(X_D')$: the new hospital menu shrinks, which is "larger" in the order-dual. So $F$ is monotone. **Lean:** [`stepHom`](../../MathlibExt/GameTheory/Matching/Contracts/Stability.lean#L298).

**12.3.** $\varnothing$: blocked by $Z = \{a\}$ (or $\{c\}$). $\{a\}$ and $\{b\}$: blocked by $\{c\}$, since the hospital chooses $c$ over either contract and doctor $d_c$ accepts it. $\{c\}$: stable; adding $a$ or $b$ leaves $C = \{c\}$. $\{a,b\}$: blocked by $\{c\}$. $\{a,c\}$, $\{b,c\}$, $\{a,b,c\}$: not IR for the hospital, which would choose only $c$. The doctors’ preferences matter: if only $d_c$ ranks unemployment above its contract, then $\{c\}$ fails doctor IR and $\{a,b\}$ is stable. No bundle can displace it without offering $c$, which $d_c$ now refuses. **Lean (all three contracts acceptable):** [`ex12_3_blocked`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L255), [`ex12_3_not_ir`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L264), [`ex12_3_stable`](../../MathlibExtTest/GameTheory/Matching/ContractsExercises.lean#L271).

---

## Week 13. Exchange cycles with a length cap

**Model.** A finite directed graph $G$ on vertices $V$ (self-loops are allowed in the graph but cannot be selected); an arc $u \to v$ means agent $u$ can take the item of agent $v$ (the orientation used in the barter-exchange model). A *feasible selection* is a set $U \subseteq V$ with a permutation $\pi$ of $U$ such that $u \to \pi(u)$ is an arc for every $u \in U$, $\pi$ has no fixed points, and every cycle of $\pi$ has length between 2 and $L$. Unselected vertices give and receive nothing. The objective is to maximize $|U|$. There are no preferences, prices or blocking pairs here; the course does not model clinical criteria or any money-based mechanism, and makes no complexity claim.

**Existence and monotonicity.** There are finitely many selections, and the empty selection is feasible, so a maximum exists. A selection feasible for cap $L$ is feasible for $L+1$, so the optimum is nondecreasing in $L$.

**Worked examples.**

- *Triangle* $0 \to 1 \to 2 \to 0$. With $L = 2$ there is no 2-cycle, so the optimum is 0. With $L = 3$ the whole triangle is selected: optimum 3.
- *Six vertices* $0,\dots,5$ with the ten arcs $0\to1$, $1\to0$, $1\to2$, $2\to3$, $3\to1$, $3\to4$, $4\to3$, $4\to2$, $2\to5$, $5\to4$. With $L = 2$: cycles $\{0,1\}$ and $\{3,4\}$, optimum 4. With $L = 3$: optimum 5, attained by $\{0,1\}$ with either triangle $2\to3\to4\to2$ or $2\to5\to4\to2$. With $L = 4$: still 5.

Contrast with Week 2: there, maximizing size could destroy stability; here size is the only objective, and the cap is what constrains it.

**Checked problem.** Does allowing a third vertex change the optimum? [`isGreatest_maxCovered`](../../MathlibExt/Combinatorics/Digraph/CyclePacking.lean#L227) and [`maxCovered_mono`](../../MathlibExt/Combinatorics/Digraph/CyclePacking.lean#L263) prove attainment and monotonicity. [`triangle_maxCovered_two_lt_three`](../../MathlibExtTest/Combinatorics/Digraph/CyclePacking.lean#L107) compares the triangle optima.

**Sources.** In §1, Abraham, Blum and Sandholm (2007) define the weighted graph model and illustrate it with a five-agent market (Fig. 1). Here the objective is unweighted coverage; the three- and six-vertex graphs above are separate worked examples.

### Exercises

**13.1 (trace).** List every cycle of length 2, 3 and 4 in the six-vertex graph.

**13.2 (inference).** Prove that the optimum is nondecreasing in $L$ and at most $|V|$, and that it is never 1.

**13.3 (proof or counterexample).** Decide: "every maximum selection for $L = 2$ is contained in some maximum selection for $L = 3$."

### Solutions

**13.1.** Length 2: $0 \leftrightarrow 1$ and $3 \leftrightarrow 4$. Length 3: $1 \to 2 \to 3 \to 1$, $2 \to 3 \to 4 \to 2$ and $2 \to 5 \to 4 \to 2$. Length 4: none. (There is one longer cycle, $1 \to 2 \to 5 \to 4 \to 3 \to 1$ of length 5; with $L \ge 5$ it covers 5 vertices, no better than the $L = 3$ optimum.) A systematic way to be sure: for each start vertex $s$, extend paths only through vertices larger than $s$ and record a cycle when an arc returns to $s$; every cycle is then found exactly once, from its smallest vertex. **Lean:** [`six_cycle_two_iff`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L301), [`six_cycle_three_iff`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L307), [`six_no_cycle_four`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L317), [`six_cycle_five_iff`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L329), [`six_no_cycle_six`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L347).

**13.2.** Monotonicity and existence as above. $|U| \le |V|$ since $U \subseteq V$. A permutation with no fixed points moves every element of $U$, so $|U| \ne 1$. **Lean:** [`maxCovered_mono`](../../MathlibExt/Combinatorics/Digraph/CyclePacking.lean#L263), [`maxCovered_le_card`](../../MathlibExt/Combinatorics/Digraph/CyclePacking.lean#L248), [`maxCovered_ne_one`](../../MathlibExt/Combinatorics/Digraph/CyclePacking.lean#L279).

**13.3.** False, but the six-vertex example does not refute *vertex-set containment*: its four vertices do occur inside a size-five optimum, with different successors. For a vertex-set counterexample take vertices $a,b,c,d$ and exactly the arcs $a \to b$, $b \to a$, $a \to c$, $c \to d$, $d \to a$. The only 2-cycle has vertices $a,b$; the only 3-cycle has $a,c,d$. Both use $a$. Thus the unique cap-2 optimum contains $b$, but the unique cap-3 optimum does not. Monotonicity of the objective value implies neither nested optimal selections nor preservation of trades. **Lean:** [`six_cap2_optimum_subset`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L168), [`not_nestedOptimalSelections`](../../MathlibExtTest/Combinatorics/Digraph/CyclePackingExercises.lean#L510).

---

## Week 14. Capstone and a dated frontier

**Capstone tasks.** From one independently compiled client: run both orientations of deferred acceptance on the Week 4 market and check that each output has zero blocking pairs among all four pairs, and that the two perfect matchings are the only ones; compare with Week 7 (a program below quota keeps its roster while full programs change residents), Week 9 (the TTC allocation, rounds and later exits) and Week 13 (the triangle's optima 0 and 3).

**How many stable matchings can there be?** Let $\mathrm{SM}(n)$ be the maximum number of stable matchings over all markets with $n$ applicants and $n$ programs and complete strict preferences. Since every stable matching is a perfect matching, $\mathrm{SM}(n) \le n!$. The Week 4 market has 2 stable matchings, so $\mathrm{SM}(2) = 2 = 2!$; trivially $\mathrm{SM}(1) = 1$. An exhaustive enumeration of all $6^6$ three-by-three profiles gives $\mathrm{SM}(3) = 3 < 3!$ (a computation, not a proof-assistant result). The literature reports $\mathrm{SM}(4) = 10$ and $\mathrm{SM}(5) = 16$; values 48 and 85 for $n = 6, 7$ are reported from recent preprints.

**Asymptotics, as of 4 December 2026.** Irving and Leather give a lower bound of $\Omega(2.28^n)$ along powers of two. Thurber extends the construction to general sizes with a polynomial loss: there are constants $A,d>0$ and $n_0$ such that $\mathrm{SM}(n)\ge A\,2.28^n/n^d$ for every $n\ge n_0$ (as summarized by Ghorbani and Mnich, §1). This is an asymptotic estimate, not a pointwise bound of $2.28$ at $n=1$. Exercise 14.3 gives a weaker bound proved in Lean for every size.

**Upper bounds.** Karlin, Oveis Gharan and Weber (2018) gave the first single-exponential bound, $2^{17n}$ for large $n$; Palmer and Pálvölgyi (2021) announced $3.55^n + O(1)$, but Kawarabayashi, Wada and Yoneda report a numerical error in that evaluation and a corrected base slightly below 4.01, so the announced 3.55 should not be cited as established. Two preprints posted in November 2026 claim further improvements: fewer than $2.999^n$ for every $n \ge 1$ (Kawarabayashi, Wada and Yoneda), and fewer than $2.81^n$ (Ghorbani and Mnich, Theorem 1, whose instance-specific bound on the log count sums contributions determined by each agent’s number of stable partners). As of the snapshot date both are preprints. The open question is the sharp exponential growth rate of $\mathrm{SM}(n)$, not whether markets with many stable matchings exist.

**Checked problem.** How big can the stable set be? [`maxStableMatchingCount_le_factorial`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L43) works for every market size; [`maxStableMatchingCount_one`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L60) and [`maxStableMatchingCount_two`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L72) certify sharp cases. The cited exponential estimates are literature results, not assumptions or outputs of this client.

**Sources.** Irving and Leather (1986); Thurber (2002); Ghorbani and Mnich (2026), §1 and Theorem 1; Kawarabayashi, Wada and Yoneda (2026), §1.2 and Appendix C; Gusfield and Irving (1989).

### Exercises

**14.1 (trace).** Count the stable matchings of the Week 4 market and of the two-block market of Week 5.

**14.2 (inference).** Prove $\mathrm{SM}(n) \le n!$, $\mathrm{SM}(1) = 1$ and $\mathrm{SM}(2) = 2$.

**14.3 (proof or counterexample).** Prove $\mathrm{SM}(n) \ge 2^{\lfloor n/2 \rfloor}$ using disjoint copies of the Week 4 market, and show this bound is not sharp at $n = 3$.

### Solutions

**14.1.** Week 4: 2 (straight and crossed). Two blocks: $2 \times 2 = 4$ (Week 5). **Lean:** [`isStable_iff`](../../CSLibExtTest/Algorithms/Lean/Matching/SideChoiceExercises.lean#L108), [`four_classification`](../../CSLibExtTest/Algorithms/Lean/Matching/GaleShapleyLatticeTests.lean#L158), [`four_stable_count`](../../CSLibExtTest/Algorithms/Lean/Matching/GaleShapleyLatticeTests.lean#L181).

**14.2.** A stable matching is a perfect matching, that is, a bijection between two $n$-element sets; there are $n!$ of them. For $n = 1$ there is one matching and it is stable. For $n = 2$, the bound gives at most 2 and the Week 4 market attains 2. **Lean:** [`maxStableMatchingCount_le_factorial`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L43), [`maxStableMatchingCount_one`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L60), [`maxStableMatchingCount_two`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchings.lean#L72).

**14.3.** Take $k = \lfloor n/2 \rfloor$ disjoint Week 4 blocks, each agent ranking its own block's two partners first, then the remaining agents in any order; if $n$ is odd, add one applicant and one program who rank each other first and are ranked last by everyone else. As in Week 5, any matching with a cross-block pair has a blocking pair inside a block (or with the extra pair, who prefer each other to anyone), so stable matchings are products of block-stable matchings, giving $2^k$. At $n = 3$ the construction gives 2, but the cyclic three-by-three profile has at least three stable matchings. That proves the bound is not sharp. The exact value $\mathrm{SM}(3) = 3$ above comes from enumeration. **Lean:** [`two_pow_half_le_maxStableMatchingCount`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchingsLowerBound.lean#L217), [`two_pow_half_lt_maxStableMatchingCount_three`](../../MathlibExt/Combinatorics/Enumerative/ExtremalStableMatchingsLowerBound.lean#L247).

---

## Bibliography

- Abraham, Blum and Sandholm, “Clearing Algorithms for Barter Exchange Markets,” *Proc. ACM EC* 2007, 295–304, §1 and Fig. 1. [Paper](https://www.cs.cmu.edu/~15326-f24/kidney_exchange.pdf) · [doi:10.1145/1250910.1250954](https://doi.org/10.1145/1250910.1250954)
- Aygün and Sönmez, “Matching with Contracts: Comment,” *American Economic Review* 103(5) (2013), 2050–2051. [doi:10.1257/aer.103.5.2050](https://doi.org/10.1257/aer.103.5.2050)
- Gale and Shapley, “College Admissions and the Stability of Marriage,” *American Mathematical Monthly* 69 (1962), 9–15, §§2–5; Theorem 1 (existence) and Theorem 2 (optimality). [Text](https://math.la.asu.edu/~halk/Gale-Shapely.pdf)
- Ghorbani and Mnich, “A $2.81^n$ upper bound on the number of stable matchings,” arXiv:2611.06494v1 (preprint, November 2026), §1 and Theorem 1. [Preprint](https://arxiv.org/html/2611.06494v1)
- Gusfield and Irving, *The Stable Marriage Problem: Structure and Algorithms*, MIT Press, 1989, §1.3.
- Hatfield and Milgrom, “Matching with Contracts,” *American Economic Review* 95 (2005), 913–935, §§I–III. [Text](https://web.stanford.edu/~milgrom/publishedarticles/Matching%20with%20Contracts-AER.pdf)
- Irving and Leather, “The Complexity of Counting Stable Marriages,” *SIAM Journal on Computing* 15 (1986), 655–667.
- Kawarabayashi, Wada and Yoneda, “A Sub-$3^n$ Upper Bound on the Number of Stable Matchings,” arXiv:2611.06604v1 (preprint, November 2026), §1.2 and Appendix C. [Preprint](https://arxiv.org/html/2611.06604v1)
- Klaus, Manlove and Rossi, “Matching under Preferences,” in Brandt et al., eds., *Handbook of Computational Social Choice*, Cambridge, 2016, ch. 14, pp. 333–355. [Chapter text (accepted version)](https://eprints.gla.ac.uk/107411/1/107411.pdf); its theorem numbers omit the chapter prefix (e.g. 5 is printed as 14.5). [Contents](https://assets.cambridge.org/97811070/60432/frontmatter/9781107060432_frontmatter.pdf)
- Knuth, *Mariages stables*, Presses de l'Université de Montréal, 1976.
- Roth, “The Economics of Matching: Stability and Incentives,” *Mathematics of Operations Research* 7 (1982), 617–628, §§4–5. [Text](https://kylewoodward.com/blog-data/pdfs/references/roth-mathematics-of-operations-research-1982A.pdf)
- Roth, “Incentive Compatibility in a Market with Indivisible Goods,” *Economics Letters* 9 (1982), 127–132, §§3–4. [Text](http://irving.vassar.edu/faculty/gj/TSE/Roth82.pdf)
- Roth, “On the Allocation of Residents to Rural Hospitals,” *Econometrica* 54 (1986), 425–427, Lemma 1 and Theorem.
- Roth, “Deferred Acceptance Algorithms: History, Theory, Practice, and Open Questions,” *International Journal of Game Theory* 36 (2008), §§1–2.
- Roth and Postlewaite, “Weak versus Strong Domination in a Market with Indivisible Goods,” *Journal of Mathematical Economics* 4 (1977), 131–137, Theorem 2.
- Roth and Sotomayor, *Two-Sided Matching*, Cambridge, 1990, Parts I and II. [Roth's matching bibliography](https://stanford.edu/~alroth/matchbib.html)
- Shapley and Scarf, “On Cores and Indivisibility,” *Journal of Mathematical Economics* 1 (1974), 23–37, §§2 and 6.
- Thurber, “Concerning the maximum number of stable matchings in the stable marriage problem,” *Discrete Mathematics* 248 (2002), 195–219. [Article](https://www.sciencedirect.com/science/article/pii/S0012365X01001947)

## Run the capstone

Build and run the two standalone clients from the repository root, with the pinned `lean-toolchain` and `lake-manifest.json`:

```sh
lake build $(awk '$1 == "import" {print $2}' docs/teaching/examples/MatchingMarkets*.lean | sort -u)
lake env lean docs/teaching/examples/MatchingMarkets.lean
lake env lean docs/teaching/examples/MatchingMarketsSolutions.lean
```

Applicant order is A, B; program indices are x = 0 and y = 1. The capstone prints `[0, 1]` for applicant proposals and `[1, 0]` for program proposals. It then checks the slack roster, the endowed-house allocation and the triangle optimum. The second client prints the types of the proofs linked in the 42 solutions. Neither client makes a claim about markets with ties, couples, payments or arbitrary hospital preferences.
