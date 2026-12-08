# Generalized CSPs with payoff functions

For a fixed finite family of `k`-ary payoffs
on `Fin q` valued in `[0,1]`, an instance is a probability distribution over payoff indices
and ordered variable scopes. Each assignment's expected payoff is the corresponding weighted
sum, and the optimum is its attained maximum over assignments. Max-`P` is the indicator-payoff
special case with arbitrary coordinatewise cyclic shifts: its constraint law is unchanged
and its value is the probability mass of satisfied shifted constraints.

We require the standard finite-instance setting and a nonempty alphabet (`q > 0`), so the
assignment space is finite and nonempty. Scopes may repeat variables, and the joint law of
shifts and scopes is unrestricted.

## Sources

- Prasad Raghavendra, "Optimal Algorithms and Inapproximability Results for Every CSP?", STOC 2008, §3.1, Definitions 3.1–3.2; Prasad Raghavendra and David Steurer, "How to Round Any CSP", FOCS 2009, §1. The cyclic-shift convention for literals is also described in Per Austrin and Elchanan Mossel, "Approximation Resistant Predicates From Pairwise Independence", CCC 2008, §1.
