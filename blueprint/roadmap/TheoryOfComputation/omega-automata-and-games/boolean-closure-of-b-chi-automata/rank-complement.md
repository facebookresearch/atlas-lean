# Rank-based complement of a Büchi automaton

For a nondeterministic Büchi automaton `a`
with states `State` over `Symbol` and a rank bound `N`, this is the nondeterministic Büchi
automaton with states `RankState State N` over `Symbol` such that:

* it moves from `x` to `y` reading `σ` exactly when (1) every `σ`-successor `q'` of every
  `q ∈ x.support` lies in `y.support`, with `y.rank q' ≤ x.rank q`; (2) every accepting state of
  `a` in `y.support` has an even rank in `y`; and (3) `y.owing` is the set of the states of
  `y.support` with an even rank in `y` that are `σ`-successors of states of `x.owing`, or of all
  states of `y.support` with an even rank in `y` if `x.owing` is empty;
* its start states are the states whose support contains every start state of `a` and whose
  obligation set `owing` is empty;
* its accepting states are the states whose obligation set is empty.

## Sources

- a variant of the complement of O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2, whose states are a level ranking into `{0, …, 2n}` or undefined, even on accepting states, and a set of states owing a visit to an odd rank, with a single start state. S. Schewe, "Büchi complementation made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672, Proposition 2.2, keeps the states with a defined rank as a separate support, which there is exactly the set of successors of the previous support. Here the rank bound `N` is a parameter, the support may contain more states than those successors, every state whose support contains the start states of `a` and whose obligation set is empty is a start state, and even ranks on accepting states are required of the target of each transition.
