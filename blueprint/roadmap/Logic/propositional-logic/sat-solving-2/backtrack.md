# Chronological backtracking at a reachable conflict

Suppose a finite derivation in
any of the three rule sets reaches an active state with a false current clause. If its trail
splits at the last decision, then a step keeps the earlier prefix, drops that decision and the
following nondecisions, and appends the complement of the decision as a nondecision. The
clause set is unchanged. The proof uses entailment of the negated decisions and freshness on
the prefix; the theorem states only the resulting transition.

## Sources

- Nieuwenhuis, Oliveras, and Tinelli, §2.4 and the proofs of Lemmas 2.7 and 2.8.
