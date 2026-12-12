# Trace normalization after a measurable change of spectral coordinates

Let $\mu_1,\mu_2$ be positive $\sigma$-finite Borel measures on $\mathbb R$, let $\nu=\mu_1+\mu_2$, and set $r_j=d\mu_j/d\nu$. Let $C(\lambda)$ be a measurable complex $2\times2$ matrix, invertible $\nu$-almost everywhere; neither $C$ nor its inverse need be uniformly bounded. Put

$$
W=C^*\operatorname{diag}(r_1,r_2)C,\qquad h=\operatorname{tr} W.
$$

To keep the same quadratic integrals while giving the matrix density trace one, the scalar measure must be **multiplied** by $h$:

$$
d\mu=h\,d\nu,\qquad R=W/h,\qquad R\,d\mu=W\,d\nu.
$$

This factorization is unique among positive trace-one matrix densities and positive $\sigma$-finite scalar measures, up to null sets for the density. The map $F\mapsto CF$ is unitary from the space with squared norm $\int F^*RF\,d\mu$ onto $L^2(\mu_1)\oplus L^2(\mu_2)$, taking measurable vector functions modulo zero seminorm. It intertwines every bounded scalar Borel multiplier. At almost every point $R$ has rank two where both channels have positive density and rank one where just one does.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md): the squared norm of the two scalar coordinates is the sum of their two squared norms.
- [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md): positivity in the two-dimensional fiber means that the Hermitian matrix gives a nonnegative quadratic form. A zero norm there need not mean that the vector itself vanishes.

## Proof depends on

- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md): since $r_1+r_2=1$ almost everywhere, the trace $h$ is the sum of the squared row lengths of $C$, weighted by $r_j$. Invertibility gives nonzero lengths, so $0<h<\infty$ almost everywhere. Thus $h\nu$ is equivalent to $\nu$ and is $\sigma$-finite (intersect a finite-measure exhaustion with the sets $h\le k$). Multiplication by $h$ cancels division by $h$ in every quadratic integral. Conversely the trace of any trace-one factorization is its scalar measure, necessarily $h\nu$: add the quadratic measures of the two coordinate unit vectors. On sets of finite scalar measure, equality of the matrix integrals gives equality of their entrywise densities almost everywhere by uniqueness of Radon–Nikodym derivatives; exhaust the line by such sets. Invertible congruence preserves the rank of the diagonal matrix, as does division by $h$.
- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md): in spectral coordinates a bounded observable acts as multiplication by its scalar symbol. Here $F^*WF=\sum_j r_j|(CF)_j|^2$, so integrating gives exactly the squared norm of $CF$ in the direct sum. This identity both descends to the quotient and makes the map an isometry. Given two target classes, take measurable finite representatives $g_1,g_2$ (zero off their active sets if needed) and put $F=C^{-1}(g_1,g_2)^{\mathsf T}$. The inverse matrix is measurable by the determinant formula. The same norm identity shows that $F$ belongs to the weighted space and its class is independent of representatives. This proves surjectivity, hence completeness of the source. Finally $C(\lambda)$ commutes with multiplication by a scalar function at that point, proving the intertwining.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=257), AMS Graduate Studies in Mathematics 157 (2014), §9.6, proof of Lemma 9.28, printed pp. 245–246, after (9.101). This is the change-of-coordinates step of the proof, not the existence theorem for Sturm–Liouville spectral transforms. The final line on p. 245 prints the reciprocal trace factor in the scalar measure as well as in the matrix. The scalar factor must instead be the trace to preserve the inner product (9.100). The argument here gives that correction and treats measurable complex changes of coordinates.
