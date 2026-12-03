# Realizable fairness preserves linear-time safety

Let $T$ be a state-labelled transition system without terminal states and let $A$ be a conjunction of [LTL fairness constraints](fair-satisfaction.md). Assume $A$ is realizable: every reachable state begins an infinite path satisfying $A$. A safety property $P$ is a set of infinite label words such that every word outside $P$ has a finite prefix none of whose infinite extensions lies in $P$. Then all initial paths of $T$ have label words in $P$ if and only if all **fair** initial paths do. The safety property need not be expressible in LTL.

The implication from all paths to fair paths holds without realizability. Conversely, take a bad prefix of a violating path. Its last state is reachable and admits a fair continuation. The fairness constraints are unaffected by adding or removing finitely many initial labels. Splicing the continuation at the common endpoint therefore gives a fair initial path with the same bad prefix.

## Depends on

- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)

## Proof depends on

The finite bad-prefix argument uses the definition of safety given above and the finite-prefix insensitivity of the infinitely-often and eventually-always tests in the fairness assumption.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, §3.5.3, Definition 3.54 and Theorem 3.55: the action-based version and its finite-prefix proof. The state-based LTL version above is stated in the lecture below.
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slides 19 and 21, “Realisable Fairness” and “Realisable Fairness and Safety”; [Lecture 3, Safety and Liveness Properties](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec3.pdf), definition of safety by bad prefixes.
