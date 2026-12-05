# Sharp bounds for the renormed prefix projections

Let $E\ne0$ be a separable real or complex Banach space with $\lambda$-BAP, $\lambda\ge1$. In its renormed coefficient space $F_W$ with gauge $\rho$, let $T_k$ be the canonical coordinate truncations and $C_k=\lambda(1+\delta_k)$ the bounds defining the disk $W$. Then $\|T_k\|_{F_W\to F_W}\le C_k$ for every $k\ge1$.

## Proof sketch

For a truncation $T_k\eta$, synthesis equals $S_k\eta$, whose norm is at most $C_k\rho(\eta)$. If $\ell\le k$, its $\ell$th partial sum is $S_\ell\eta$, so the normalized gauge term is at most $\rho(\eta)\le C_k\rho(\eta)$. If $\ell>k$, that partial sum is $S_k\eta$, and division by $C_\ell\ge1$ gives the same upper bound. Take the maximum and supremum in the gauge.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [The controlled renorming disk](controlled-renorming-disk.md)
- [The gauge of the controlled disk](explicit-controlled-gauge.md)
- [The controlled norm is equivalent and complete](controlled-norm-equivalence.md)
- [The coordinate basis survives the renorming](renormed-coordinate-basis.md)

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Theorem 1.2, Equation (4) and the ensuing operator-norm bound, p. 7.
