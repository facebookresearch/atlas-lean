# Symmetric pairing of principal parts at the integers

Prescribe the principal part $1/(z-p)$ at each $p\in\mathbb Z$. For no $z\in\mathbb C\setminus\mathbb Z$ do the terms $1/(z-p)$, $p\in\mathbb Z$, have an unordered sum: at each such $z$, the sums over finite sets of integers do not converge as those sets increase. Pairing the terms at $n$ and $-n$ gives a different conclusion. The sequence

$$S_N(z)=\frac1z+\sum_{n=1}^N\left(\frac1{z-n}+\frac1{z+n}\right)=\frac1z+\sum_{n=1}^N\frac{2z}{z^2-n^2}$$

converges uniformly on each compact subset of $\mathbb C\setminus\mathbb Z$. Its limit is meromorphic with the prescribed simple poles and no other poles. No polynomial correction terms are needed for this pairing.

## Related topics

- [Mittag-Leffler theorem for a sequence of poles with polynomial principal parts](mittag-leffler-2.md): the general existence theorem permits polynomial corrections, whereas here pairing opposite poles already gives convergence.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=218), v1.10 (November 5, 2026), §9.4, Example 9.4.2, printed pp. 218–219. The convergence assertions are stated in the example; their proofs are posed as an exercise in [Exercise 9.4.1, p. 219](https://www.jirka.org/ca/ca.pdf#page=219).
- Pinned Mathlib: [pointwise summability of the paired terms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L215-L224) and [identification of their sum via cotangent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L226-L239).
