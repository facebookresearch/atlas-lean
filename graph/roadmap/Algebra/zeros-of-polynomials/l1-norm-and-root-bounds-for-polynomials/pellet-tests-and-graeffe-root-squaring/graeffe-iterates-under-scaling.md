# Graeffe iteration squares an overall scalar factor

Let $P\in\mathbb C[X]$ have degree $n\ge2$, and let $\lambda\in\mathbb C$ be nonzero. For a polynomial $Q$ of degree $n$ and a nonnegative integer $j$, write $Q^{[j]}$ for its $j$-th Graeffe iterate, with $Q^{[0]}=Q$. Then for every nonnegative integer $j$,

$$(\lambda P)^{[j]}=\lambda^{2^j}P^{[j]}.$$

## Depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)

## Proof depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md) — multiplying a polynomial by a nonzero scalar multiplies both its even and odd parts by that scalar without changing the degree sign in the transform. The quadratic expression for the transform therefore squares the scalar factor.
- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md) — each iterate retains degree $n$. Induct from $j=0$, using $(\lambda^{2^j})^2=\lambda^{2^{j+1}}$ at the next step.

## Remarks

The identity follows directly from the recurrence in Algorithm 1 of the cited arXiv preprint (version 4).

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §3.2, Algorithm 1, Definition 2, and Theorem 3, p. 14.
