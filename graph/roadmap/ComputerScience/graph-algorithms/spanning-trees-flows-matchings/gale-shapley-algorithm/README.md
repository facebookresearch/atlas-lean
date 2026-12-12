# Gale–Shapley algorithm

## Preferences

- [Preference order of a ranking](to-order.md)
- [Proposers' preferences from rankings](mprefs.md)
- [Receivers' preference profile from rankings](wprefs.md)

## The algorithm

- [Deferred-acceptance state](state.md)
- [Initial state of deferred acceptance](init.md)
- [Free proposer](free.md)
- [Receiver's holder after a proposal](new-holder.md)
- [A proposal](propose.md)
- [Choosing the next proposer](chooser.md)
- [Running deferred acceptance](run.md)
- [Deferred acceptance](gale-shapley.md)

## The invariant

- [Invariant of deferred acceptance](inv.md)
- [A stable matching has no blocking pair](not-blocking.md)
- [Rejected proposals bound stable partners](le-rank-of-rejected.md)
- [Cases of the receiver's new holder](new-holder-cases.md)

## Termination within $n^2$ proposals

- [Remaining proposals](remaining.md)
- [A proposal adds one to the proposal count](sum-next-propose.md)
- [Deferred acceptance makes at most n² proposals](sum-next-gale-shapley-le.md)

## The output is a perfect matching

- [When deferred acceptance stops, every proposer is held](held-of-done.md)
- [Every receiver holds someone once every proposer is held](holds-of-held.md)
- [Receiver's partner](partner-w.md)
- [Proposer's partner](partner-m.md)
- [The Gale-Shapley matching](gs-matching.md)

## Stability and optimality

- [A proposer's final partner is his last proposal](exists-rank-gs-matching.md)
- [The Gale-Shapley matching is stable](is-stable-gs-matching.md)
- [Proposer-optimality](gs-matching-proposer-optimal.md)
- [Receiver-pessimality](gs-matching-receiver-pessimal.md)

## Strict total orders as rankings

- [Rank under a strict total order](order-rank.md)
- [Every strict total order on $\{0, \dots, n-1\}$ is given by a ranking](exists-to-order-eq.md)
- [Gale-Shapley serves every preference profile with $n$ proposers and $n$ receivers](exists-rankings-gs-matching.md)
- [Deferred acceptance is a man-optimal stable mechanism](exists-is-man-optimal-stable-mechanism.md)

## Rankings, preference orders and the Gale–Shapley matching

- [A ranking is determined by its preference order](to-order-injective.md)
- [Rankings and preference orders correspond one to one](ranking-equiv.md)
- [The correspondence sends a ranking to its preference order](ranking-equiv-apply.md)
- [Rank-function orders are ranking orders](rank-order-eq-to-order.md)
- [The men's preferences of a profile are the proposers' preferences of its rankings](man-prefs-eq-mprefs.md)
- [The women's preferences of a profile are the receivers' preferences of its rankings](woman-prefs-eq-wprefs.md)
- [The Gale–Shapley matching is a stable matching of its profile](is-stable-matching-gs-matching.md)
- [The Gale–Shapley matching is man-optimal stable](is-man-optimal-stable-gs-matching.md)
- [The man-optimal stable matching is the Gale–Shapley matching](is-man-optimal-stable-iff-eq-gs-matching.md)
- [Receiver-proposing deferred acceptance is stable](is-stable-gs-matching-symm.md)

## Deferred acceptance computes the ends of the lattice of stable matchings

- [Proposer-proposing deferred acceptance is the top stable matching](top-eq-gs-matching.md)
- [Receiver-proposing deferred acceptance is the bottom stable matching](bot-eq-gs-matching-symm.md)
- [Every stable matching lies between the two deferred-acceptance outcomes](gs-matching-symm-le-le-gs-matching.md)

## Deferred Acceptance Incentives

- [Order DAMechanism](order-damechanism.md)
- [Order DAMechanism truthful](order-damechanism-truthful.md)

## A size-two boundary for truthful stable mechanisms

- [Gale–Shapley algorithm](order-damechanism-two-strategy-proof.md)

## Last Proposal Bound

- [Gale–Shapley algorithm](sum-next-le-last-receiver.md)

## Related topics

- [Stable matching mechanisms and incentives](../../../../GameTheory/matching-markets/stable-matching-mechanisms-and-incentives/README.md): deferred acceptance read as a mechanism, and its incentive properties (Roth 1982).
