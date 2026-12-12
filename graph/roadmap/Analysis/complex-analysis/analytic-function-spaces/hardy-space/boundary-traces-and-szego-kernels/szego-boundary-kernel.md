# The boundary Szegő kernel represents the Poisson evaluation functional

For each $z\in U$ in a bounded smooth domain there is a unique vector $s_z\in H^2(\partial U)$ such that $Pf(z)=\langle f,s_z\rangle$ for all $f\in H^2(\partial U)$. The boundary Szegő kernel is $S_U(z,\bar\zeta)=\overline{s_z(\zeta)}$, and hence

$$Pf(z)=\int_{\partial U} f(\zeta)S_U(z,\bar\zeta)\,d\sigma(\zeta).$$

For fixed $z$ the boundary kernel in this equality is specified only up to a surface-measure null set. The reproducing kernel for the trace subspace and the real Poisson kernel are not being identified as boundary functions.

## Depends on

- [The boundary Hardy space as a closure of holomorphic traces](boundary-trace-closure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Interior Poisson evaluation is a bounded functional on the boundary Hardy space](interior-evaluation-of-boundary-data.md): apply boundedness for the fixed interior point.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md): the trace space is a closed subspace of the Hilbert space of square-integrable boundary functions. Exchange the arguments in the base Riesz convention to obtain the representing vector with the convention linear in the first argument.

## Related topics

- [Szegő kernel of the Hardy space](../szego-kernel.md): the base kernel vector is in a normalized unit-disc coefficient model, not an almost-everywhere boundary kernel for general surface measure.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, Riesz representing vector on p. 165, kernel definition and boundary reproducing integral on p. 166.
