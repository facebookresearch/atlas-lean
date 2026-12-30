# Projection trace in the stabilized free group algebra

Let $M$ be the [right-translation commutant](stabilized-right-translation-commutant.md) on $\ell^2(\mathbb N\times\mathbb F_2)$. Write $u_k=\delta_{(k,e)}$ for the vector at the group identity in copy $k$. For a projection $p=p^*=p^2$ in $M$ put

$$
d(p)=\sum_{k\in\mathbb N}\|p u_k\|^2\in[0,\infty].
$$

Then $d$ is countably additive on mutually orthogonal projections, with their sum taken in the strong operator topology. For every $v\in M$ such that $v^*v$ and $vv^*$ are projections, $d(v^*v)=d(vv^*)$, even when the values are infinite.

If $p$ is supported on the first $m\ge 1$ copies, meaning $p=E_m p E_m$ for their coordinate projection $E_m$, then $d(p)/m$ is the normalized matrix trace of $p$ over $L(\mathbb F_2)$. Explicitly this is the average of the canonical group traces of its $m$ diagonal blocks.

## Depends on

- [Stabilized right-translation commutant and its matrix corners](stabilized-right-translation-commutant.md)
- [Star projection](../../../../Algebra/star-structures/star-projections/statement.md)
- [Canonical group trace](tracial-group-factor-rigidity/canonical-trace.md)

## Proof depends on

- [Square-summable complex functions](../isomorphism-of-free-group-factors/group-l2.md) for the squared norms of the matrix columns.

## Expansion

Treat orthogonal sums and invariance under partial isometries separately. Compare the coordinate sum with the normalized trace only after restricting to a finite matrix corner.

## Sources

- Additivity, invariance and the block formula are derived here. For the trace conventions see K. Dykema, [*Interpolated free group factors*](https://arxiv.org/abs/funct-an/9211012), Pacific J. Math. 163 (1994), Remark 3.1(1)–(3), on group, matrix and tensor product traces.
