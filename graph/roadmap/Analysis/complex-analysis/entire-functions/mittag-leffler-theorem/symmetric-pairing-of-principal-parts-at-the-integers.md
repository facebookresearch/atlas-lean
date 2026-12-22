# Symmetric pairing of principal parts at the integers

Prescribe the principal part $1/(z-p)$ at each $p\in\mathbb Z$. For no $z\in\mathbb C\setminus\mathbb Z$ do the terms $1/(z-p)$, $p\in\mathbb Z$, have an unordered sum: at each such $z$, the sums over finite sets of integers do not converge as those sets increase. Pairing the terms at $n$ and $-n$ gives a different conclusion. The sequence

$$S_N(z)=\frac1z+\sum_{n=1}^N\left(\frac1{z-n}+\frac1{z+n}\right)=\frac1z+\sum_{n=1}^N\frac{2z}{z^2-n^2}$$

converges uniformly on each compact subset of $\mathbb C\setminus\mathbb Z$. Its limit is meromorphic with the prescribed simple poles and no other poles. No polynomial correction terms are needed for this pairing.

## Depends on

- [Principal part with finitely many coefficients](principal-part.md): only the coefficient of $(z-p)^{-1}$ is present, and it is $1$.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): a compact set $K$ in the punctured plane is contained in some $|z|\le R$. For $n>2R$ the paired term is bounded on $K$ by $4R/n^2$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the majorants are summable, since for $n\ge2$ one has $1/n^2\le1/(n-1)-1/n$. By contrast, for fixed $z$ the real part of $n/(z-n)$ tends to $-1$; hence sums over the unpaired positive block $M<n\le2M$ have real part at most $-1/4$ for all sufficiently large $M$. These finite tails rule out convergence over arbitrary finite sets.
- [The principal part is analytic away from its pole](principal-part-analytic-at.md): near a given integer isolate its one singular term; the other finitely many terms at small indices are holomorphic there.
- [The principal part is meromorphic](principal-part-meromorphic-at.md): near each integer the limit is the principal part plus a holomorphic remainder, so it is meromorphic there; meromorphicity concerns a punctured neighborhood, not a chosen value at the pole.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the same tail bound holds on a small closed disc about the integer after the singular term is removed. Thus the remainder is holomorphic there; off the integers all partial sums are holomorphic locally.

## Related topics

- [Mittag-Leffler theorem for a sequence of poles with polynomial principal parts](mittag-leffler-2.md): the general existence theorem permits polynomial corrections, whereas here pairing opposite poles already gives convergence.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=218), v1.10 (November 5, 2026), §9.4, Example 9.4.2, printed pp. 218–219. The convergence assertions are stated in the example; their proofs are posed as an exercise in [Exercise 9.4.1, p. 219](https://www.jirka.org/ca/ca.pdf#page=219). The estimates above independently verify the assertions.
- Pinned Mathlib: [pointwise summability of the paired terms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L215-L224) and [identification of their sum via cotangent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L226-L239).
