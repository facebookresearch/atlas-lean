# Undecidability of almost-sure reachability with loss on send

The result to establish is that no multi-stack Turing machine decides
Reach-PLCS, even with unit transition weights. The loss probability is a
rational input shared by all sends. The question concerns a single target
control state and probability one, not positive probability. The reduction
uses an interior loss probability, not an assertion of undecidability at
each endpoint.

## Depends on

- [Probabilistic lossy channel systems with loss on send](loss-on-send-systems.md)
- [Probability-one control-state reachability with loss on send](probability-one-channel-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Control-state reachability with perfect FIFO channels](perfect-channel-reachability.md)
- [Control-state reachability with one perfect FIFO channel is undecidable](one-perfect-channel-undecidable.md)
- [Normal form for reachability with one perfect channel](one-perfect-channel-normal-form.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Specify a total mapping reduction from one-channel Reach-CFSM using the normal form, a data channel, a retransmission counter and a restart counter, with all three channels subject to loss on send.
- Encode the mode flags in finite control, use a single target, and choose a rational $0<\lambda<1$ and integer repetition count $r$ with $r(1-\lambda)>2$.
- Map invalid inputs to a fixed no-instance with two states, start $0$, target $1$, three channels, one letter, loss probability $1/2$ and only a unit-weight empty loop at each state.
- Prove that with positive probability every simulated send retains at least two copies, so an unreachable target is avoided throughout all rounds on that event.
- Prove that a reachable target is visited almost surely across the restarted rounds, accounting for residual end markers when bounding the probability of following a finite computation.

## Remarks

The source's claims beyond the statement above. Abdulla, Baier, Iyer and
Jonsson (§3, p. 7) distinguish the safety question about reaching a bad
state from the liveness question about repeated visits. In §§1 and 9 they
contrast loss on send with the rule studied by Baier and Engelen, where a
loss step can delete a queued message. They report decidability of checking
linear-time temporal logic with probability one for that rule when the loss
probability is at least $1/2$.

## Sources

- Parosh Aziz Abdulla, Christel Baier, S. Purushothaman Iyer and Bengt Jonsson, *Simulating perfect channels with probabilistic lossy channels*, Information and Computation 197 (2005), 22–40. [Authors’ manuscript, 7 June 2004](https://www.it.uu.se/research/docs/fm/apv/publications/files/plcs_detailed.ps), linked from the [authors’ journal record](https://www.it.uu.se/research/docs/fm/apv/publications/bibhtml/ABIJ_problossy_journal.html): §§4–5, pp. 7–15, Figures 1–4 (simulation); §6, pp. 15–17 (equal weights and rounds); §7, pp. 17–22 (choice of $r$, Lemmas 12–16); §8, Theorems 17–18, pp. 22–23 (correspondence and undecidability); §§1 and 9, pp. 2–3 and 23 (comparison). [Publisher’s edition](https://doi.org/10.1016/j.ic.2004.12.001) (not read; unverified).
- Parosh Abdulla, Christel Baier, Purushothaman Iyer and Bengt Jonsson, [*Reasoning about Probabilistic Lossy Channel Systems*](https://doi.org/10.1007/3-540-44618-4_24), preliminary version, CONCUR 2000, LNCS 1877, pp. 320–333 (not read; unverified).
