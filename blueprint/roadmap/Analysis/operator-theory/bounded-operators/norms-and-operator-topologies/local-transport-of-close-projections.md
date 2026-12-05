# Close projections admit a local bounded transport

For bounded projections $P_0,P$ on a complex Banach space $E$, put $W=PP_0+(I-P)(I-P_0)=I+(P-P_0)(2P_0-I)$. If $\|(P-P_0)(2P_0-I)\|<1$, then $W$ is invertible and $WP_0=PW$. If $P=P(z)$ is norm-holomorphic near $z_0$ with $P(z_0)=P_0$, then $W(z)$ and $W(z)^{-1}$ are holomorphic near $z_0$.

## Proof sketch

Expand the product formula and use idempotency to verify the intertwining. The displayed bound gives the inverse by Neumann series; the holomorphic inverse theorem gives parameter holomorphy. W maps rangeP0 bijectively onto rangeP, preserving finite rank.

## Depends on

- [Bounded linear operators between normed spaces](bounded-linear-operator.md)

## Proof depends on

- [Neumann-series inversion for bounded operators](../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)
- [A bounded inverse persists holomorphically](../../spectral-theory/unbounded-spectral-theory/operator-perturbations/bounded-holomorphy-and-graph-models/holomorphic-bounded-inverse.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), I (4.36)–(4.37), p. 33 (the operator $U\prime$ and the Banach-space footnote); II Remark 4.4, (4.18), p. 102 (the algebraic holomorphic transport). The displayed sufficient norm condition comes from the Neumann series for $W$.
