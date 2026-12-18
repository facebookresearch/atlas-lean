# The Bergman kernel represents interior evaluation by a volume integral

Let $U\subseteq\mathbb C^n$ be a domain. For every $z\in U$ there is a unique $k_z\in A^2(U)$ with $f(z)=\langle f,k_z\rangle$ for all $f\in A^2(U)$. Write $U^*=\{\bar w:w\in U\}$ and $K_U(z,\bar w)=\overline{k_z(w)}$. With this convention the reproducing formula is

$$f(z)=\int_U f(w)K_U(z,\bar w)\,dV(w).$$

The second argument ranges over the conjugate domain, not over the closure of the domain.

## Depends on

- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)
- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The Bergman norm controls the supremum on every compact subset](compact-evaluation-bound.md): take the compact set consisting of the evaluation point.
- [The Bergman space is a closed Hilbert subspace of the volume L² space](closed-hilbert-subspace.md): use completeness in the Riesz representation theorem.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): exchange the two arguments of the base inner product to match the convention linear in the first argument.

## Related topics

- [Bounded point-evaluation functional on the Bergman space](../bergman-space/bergman-eval-clm.md): the unit-disc coefficient model uses the opposite convention for the inner product.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, point evaluation, representing vector and equation (5.1), p. 162.
