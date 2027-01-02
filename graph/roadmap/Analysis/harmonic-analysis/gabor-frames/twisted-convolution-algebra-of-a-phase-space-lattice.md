# The twisted convolution algebra of a phase-space lattice

Let $d\ge1$, let $\Lambda\subset\mathbb R^{2d}$ be a full-rank lattice, and for $\lambda=(x,\omega)$ and $\mu=(y,\eta)$ in $\Lambda$ put $c(\lambda,\mu)=e^{-2\pi i\langle x,\eta\rangle}$. For $a,b\in\ell^1(\Lambda)$ define the *twisted convolution* and the *involution* by

$$
(a\mathbin\natural b)_\lambda=\sum_{\mu\in\Lambda}c(\mu,\lambda-\mu)\,a_\mu\,b_{\lambda-\mu},\qquad
(a^*)_\lambda=c(\lambda,\lambda)\,\overline{a_{-\lambda}}\qquad(\lambda\in\Lambda),
$$

and let $\pi(a)=\sum_{\lambda\in\Lambda}a_\lambda\,\pi(\lambda)$, with the [time-frequency shifts](../time-frequency-representations/time-frequency-shift-operators.md) $\pi(\lambda)$ on $L^2(\mathbb R^d)$.

1. With these operations and the norm $\|a\|_1=\sum_\lambda|a_\lambda|$, the space $\ell^1(\Lambda)$ is a complex Banach algebra, with the unit $\delta_0$ of norm $1$ and with an isometric involution.
2. The map $a\mapsto\pi(a)$ is an injective homomorphism of unital algebras with involution from $\ell^1(\Lambda)$ to the bounded operators on $L^2(\mathbb R^d)$, and $\|\pi(a)\|\le\|a\|_1$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)
- [Conjugating a lattice series of time-frequency shifts gives an operator-valued Fourier series](conjugating-a-lattice-series-by-time-frequency-shifts.md), item 2, for the injectivity

## Expansion

- Source check: compare the phase factors of the two operations with those of the article cited below.

## Sources

- K. Gröchenig and M. Leinert, *Wiener's lemma for twisted convolution and Gabor frames*, J. Amer. Math. Soc. 17 (2004), 1–18, <https://doi.org/10.1090/S0894-0347-03-00444-2> (not read; unverified), as background. The statement in this form and its proof are derived here.
