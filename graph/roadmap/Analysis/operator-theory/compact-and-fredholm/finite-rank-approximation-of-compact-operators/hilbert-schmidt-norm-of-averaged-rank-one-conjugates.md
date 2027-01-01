# The squared Hilbert–Schmidt norm of the time average of the Heisenberg conjugates of a rank-one operator tends to the product spectral mass of the diagonal

Let $A$ be a self-adjoint operator, possibly unbounded, on a separable complex Hilbert space $H$, with inner product linear in the second entry. Let $P_A$ be its projection-valued measure, $U(t)=e^{-itA}$ for real $t$, and, for $u\in H$, $\mu_u(B)=\|P_A(B)u\|^2$ the scalar spectral measure of $u$ on Borel $B\subseteq\mathbb R$. For an eigenvalue $\lambda$ of $A$ write $P_\lambda=P_A(\{\lambda\})$. For $u,v\in H$ let $\theta_{u,v}$ be the rank-one operator $x\mapsto\langle v,x\rangle u$. Write $\|M\|_{\rm HS}^2=\sum_k\|Me_k\|^2\in[0,\infty]$ for an orthonormal basis $(e_k)$ of $H$; this value does not depend on the basis. For $T>0$ put

$$
M_T=\frac1T\int_0^TU(t)^*\theta_{u,v}U(t)\,dt,
$$

the integral of an operator-norm continuous function.

**Lemma.** For every $T>0$, $M_T$ is a Hilbert–Schmidt operator with

$$
\|M_T\|_{\rm HS}^2=\iint\Bigl|\frac1T\int_0^Te^{-is(\lambda-\lambda')}\,ds\Bigr|^2\,d\mu_u(\lambda)\,d\mu_v(\lambda'),
$$

and, as $T\to\infty$,

$$
\|M_T\|_{\rm HS}^2\longrightarrow(\mu_u\otimes\mu_v)\bigl(\{(\lambda,\lambda'):\lambda=\lambda'\}\bigr)=\sum_{\lambda\in\sigma_{\rm p}(A)}\mu_u(\{\lambda\})\,\mu_v(\{\lambda\}).
$$

If $u=0$ or $v=0$, both sides are $0$.

## Depends on

- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md), for the unitary group $U(t)$.
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md), for the scalar spectral measures $\mu_u$ and $\mu_v$.

## Proof depends on

- [For a self-adjoint operator on a separable Hilbert space and a compact operator $K$, the Heisenberg conjugate $U(t)^*KU(t)$ depends continuously on $t$ in operator norm](norm-continuity-of-heisenberg-conjugates-of-a-compact-operator.md), for continuity of the integrand.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for the conjugate of a rank-one operator.
- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md) and [Hilbert–Schmidt operator on ℓ²](../hilbert-schmidt-operators/hs-operator.md), through orthonormal coordinates (finite matrices when $H$ is finite-dimensional), for Hilbert–Schmidt operators as square-summable matrices.
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for the coordinate expression of the Hilbert–Schmidt norm and of the rank-one pairing.
- [Hilbert–Schmidt norm of the truncation error tends to zero](../hilbert-schmidt-operators/tendsto-hs-norm-sq-sub-hs-trunc.md), through the same coordinates, for the density of finite-rank operators in the Hilbert–Schmidt norm.
- [Hilbert–Schmidt norm of a rank-one matrix](../hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md), for the Hilbert–Schmidt norm of a rank-one operator.
- [Operator norm is at most the Hilbert–Schmidt norm](../hilbert-schmidt-operators/norm-hs-operator-le.md), for the comparison of the operator and Hilbert–Schmidt norms.
- [Continuous linear maps commute with interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md), for identifying the operator-norm and Hilbert–Schmidt integrals and moving coefficient functionals inside them.
- [Scalar coefficient identity of the spectral integral](../../spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md), for coefficients of $U(s)$ as Fourier transforms of the scalar spectral measures.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for exchanging time and spectral integrals.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the limit of bounded integrands.
- [For a self-adjoint operator, a vector orthogonal to every eigenvector has a scalar spectral measure without atoms](vectors-orthogonal-to-all-eigenvectors-have-atom-free-spectral-measures.md), for atoms lying at eigenvalues.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
