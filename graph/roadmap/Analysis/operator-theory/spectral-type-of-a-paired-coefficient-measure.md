# Spectral type of a paired coefficient measure

Let $A$ be self-adjoint on a separable complex Hilbert space, with spectral projections $P_A(B)$ for real Borel sets $B$. For $u,v$ in the Hilbert space write

$$\mu_v(B)=\|P_A(B)v\|^2,\qquad \mu_{u,v}(B)=\langle u,P_A(B)v\rangle,$$

with the inner product linear in its second entry. If $\mu_v$ is absolutely continuous, singular continuous, or pure point, then $\mu_{u,v}$ has the corresponding property for every $u$. For the complex measure these properties refer to its total variation. In the three cases this means, respectively, absolute continuity relative to Lebesgue measure; concentration on a Lebesgue-null set with zero mass at every singleton; and concentration on a countable set. The coefficient measure may vanish: it need not have the same null sets as $\mu_v$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P_A$ is the spectral resolution of the self-adjoint, possibly unbounded operator $A$, and it defines both measures.
- [Absolutely continuous, singular continuous and pure point spectral subspaces](spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md): it defines the three spectral types of $\mu_v$ used in the hypothesis.
- [Finite complex coefficient measure of a PVM](spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md): the two entries fix a complex measure; taking the same entry twice gives a positive measure.
- [Absolute continuity of a vector measure with respect to another](../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md): absolute continuity transfers null sets from the reference measure.
- [Mutually singular vector measures](../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md): singularity with respect to Lebesgue measure means the spectral mass is carried by a Lebesgue-null Borel set.

## Proof depends on

- [Projection-valued measures on a Hilbert space](spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): orthogonality gives $\mu_v(B)=\|P_A(B)v\|^2$. In particular $P_A(B)v=0$ whenever $B$ is $\mu_v$-null.
- [Local total-variation bound for a spectral coefficient](spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure-variation-le.md): the local variation on $B$ is at most $\|u\|\,\|P_A(B)v\|$. This transfers a null complement of a carrying set and, in the singular continuous case, the nullity of every singleton.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=163), AMS Graduate Studies in Mathematics 157 (2014), §5.2, first paragraph after the proof of Theorem 5.5, p. 151. It asserts the three cases for a coefficient with arbitrary first vector. See §3.1, (3.15), p. 101, for the coefficient convention and §3.3, (3.86)–(3.87), pp. 118–119, for the spectral types.
