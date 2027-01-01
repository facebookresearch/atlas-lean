# Bounded operators that commute with all time-frequency shifts are scalar

Let $d\ge1$ and let $\pi(z)$, $z\in\mathbb R^{2d}$, be the [time-frequency shifts](time-frequency-shift-operators.md) on $L^2(\mathbb R^d)$, whose inner product $\langle\cdot,\cdot\rangle$ is taken linear in the first argument and conjugate-linear in the second. If a bounded linear operator $T$ on $L^2(\mathbb R^d)$ satisfies

$$
T\,\pi(z)=\pi(z)\,T\qquad\text{for every }z\in\mathbb R^{2d},
$$

then $T=c\,I$ for a complex number $c$, and $c=\langle Tg,g\rangle$ for every unit vector $g\in L^2(\mathbb R^d)$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md), for the notation $V_gf(z)=\langle f,\pi(z)g\rangle$
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)

## Expansion

- Source check: find a place in a textbook on time-frequency analysis for the statement, and cite it with an exact locator.

## Related topics

- [Stone–von Neumann uniqueness theorem](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/stone-von-neumann-uniqueness-weyl-ccr.md), whose item 1 states the irreducibility of the same operators, in another normalization, through closed invariant subspaces

## Sources

- The statement in this form and its proof are derived here.
