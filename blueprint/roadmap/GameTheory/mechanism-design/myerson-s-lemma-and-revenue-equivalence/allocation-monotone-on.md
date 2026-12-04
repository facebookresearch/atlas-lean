# Monotonicity of incentive-compatible allocations

A single-parameter mechanism is given by an allocation rule $Q : \mathbb{R} \to \mathbb{R}$ and a payment rule $P : \mathbb{R} \to \mathbb{R}$: an agent of value $t$ who reports $s$ gets the utility $t\,Q(s) - P(s)$, and $U(t) = t\,Q(t) - P(t)$ is its truthful utility.
If $(Q, P)$ is incentive compatible on $[a, b]$, then $Q$ is monotone (nondecreasing) on $[a, b]$
(Myerson 1981, (4.2); Nisan 2007, Theorem 9.39 (i)).
In the same way, in an auction with $n$ bidders that is dominant-strategy incentive compatible on nonnegative values and bids, each bidder's allocation is nondecreasing in its own nonnegative bid when the other bids are fixed and nonnegative.

## Informally uses

- [Myerson's inequality (4.6)](is-incentive-compatible-on-iff-utility.md): applied twice, with the two values exchanged.

## Sources

- R. B. Myerson, "Optimal auction design", *Mathematics of Operations Research* 6(1) (1981), 58–73, proof of Lemma 2, (4.2).
- N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, proof of Theorem 9.39.
