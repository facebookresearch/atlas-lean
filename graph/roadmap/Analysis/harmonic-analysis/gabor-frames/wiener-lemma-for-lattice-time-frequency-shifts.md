# Wiener's lemma for absolutely summable series of time-frequency shifts on a lattice

Let $d \ge 1$, let $\Lambda = L \mathbb Z^{2d} \subset \mathbb R^{2d}$ ($L \in \mathrm{GL}_{2d}(\mathbb R)$) be a full-rank lattice, and let $\pi(\lambda)$ be the time-frequency shifts, acting on $L^2(\mathbb R^d)$. For $a \in \ell^1(\Lambda)$ the series

$$
\pi(a) = \sum_{\lambda \in \Lambda} a_\lambda\, \pi(\lambda)
$$

converges absolutely in the operator norm of $\mathcal B(L^2(\mathbb R^d))$, and $a$ is determined by $\pi(a)$.

**Theorem.** If $a \in \ell^1(\Lambda)$ and $\pi(a)$ is invertible in $\mathcal B(L^2(\mathbb R^d))$, then there is $b \in \ell^1(\Lambda)$ with $\pi(a)^{-1} = \pi(b)$.

By the commutation relations of time-frequency shifts, the operators $\pi(a)$ with $a \in \ell^1(\Lambda)$ form a unital $*$-subalgebra of $\mathcal B(L^2(\mathbb R^d))$, with the twisted convolution of $\ell^1(\Lambda)$ as product; the theorem says that this subalgebra contains the inverse of each of its elements that is invertible in $\mathcal B(L^2(\mathbb R^d))$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Wiener's lemma for Fourier series with coefficients in a Banach algebra](../fourier-series/absolutely-convergent-fourier-series/wiener-lemma-with-banach-algebra-coefficients.md)
- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)
- [Conjugating a lattice series of time-frequency shifts gives an operator-valued Fourier series](conjugating-a-lattice-series-by-time-frequency-shifts.md)
- [Bounded operators that commute with all time-frequency shifts are scalar](../time-frequency-representations/operators-commuting-with-all-time-frequency-shifts.md), used in the previous page
- [The twisted convolution algebra of a phase-space lattice](twisted-convolution-algebra-of-a-phase-space-lattice.md), for the subalgebra in the last paragraph

## Expansion

The three steps of the proof have pages, listed above: the twisted convolution algebra with its injective representation, the time-frequency shifts having only scalar operators as their commutant, and the operator-valued Fourier series obtained by conjugating $\pi(a)$ with all time-frequency shifts. It remains to compare the statement with Theorem 1.1 of Gröchenig and Leinert.

## Sources

- K. Gröchenig and M. Leinert, [*Wiener's lemma for twisted convolution and Gabor frames*](https://doi.org/10.1090/S0894-0347-03-00444-2), J. Amer. Math. Soc. 17 (2004), 1–18, Theorem 1.1 (not read; unverified), for Wiener's lemma for twisted convolution on a lattice.

The statement for an arbitrary full-rank lattice is derived here.
