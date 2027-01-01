# Dirichlet eigenbasis of the Laplacian with resolvent and heat expansions

Let $\Omega\subset\mathbb R^d$ be bounded, nonempty and open with smooth boundary, and let $A=-\Delta$ be the Dirichlet Laplacian on $L^2(\Omega)$: the self-adjoint operator of the form $\int_\Omega\nabla u\cdot\overline{\nabla v}\,dx$ on $H^1_0(\Omega)$. Then there are an orthonormal basis $(\varphi_k)_{k\ge1}$ of $L^2(\Omega)$ of real functions $\varphi_k\in C^\infty(\overline\Omega)\cap H^1_0(\Omega)$ and reals $0<\lambda_1\le\lambda_2\le\cdots$ with $\lambda_k\to\infty$ and $A\varphi_k=\lambda_k\varphi_k$, every eigenvalue of $A$ being one of the $\lambda_k$. For every $f\in L^2(\Omega)$, every real $\lambda\notin\{\lambda_k\}$ and every $s\ge0$,

$$
(A-\lambda)^{-1}f=\sum_k\frac{\langle\varphi_k,f\rangle}{\lambda_k-\lambda}\varphi_k,\qquad e^{-sA}f=\sum_ke^{-s\lambda_k}\langle\varphi_k,f\rangle\varphi_k,
$$

the series converging in $L^2(\Omega)$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the resolvent and the semigroup of a self-adjoint operator through its spectral resolution and bounded Borel calculus.

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): a closed nonnegative form is the form of a unique nonnegative self-adjoint operator.
- [Operator representing a closed semibounded form](../../../../operator-theory/spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md): the operator of a closed semibounded form: $u\in D(A)$ with $Au=f$ exactly when the form against every $v$ in the form domain equals $\langle v,f\rangle$, which gives $AKf=f$.
- [Poincaré inequality on W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md): the Poincaré inequality on $W^{1,2}_0$.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md): the Riesz representation theorem.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): compactness of the embedding of $H^1(\Omega)$ in $L^2(\Omega)$.
- [Riesz–Schauder theorem, kernel part](../../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/finite-dimensional-ker.md): for a compact operator and $\mu\ne0$, the kernel of $\mu I-T$ is finite-dimensional.
- [Finiteness of large eigenvalues of a compact self-adjoint operator](../../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/finite-eigenvalues-of-ge.md): a compact self-adjoint operator has finitely many eigenvalues of modulus at least $\varepsilon$.
- [Orthogonal complement of the nonzero-eigenvalue eigenspaces](../../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/orthogonal-i-sup-eigenspaces-ne-zero-eq.md): for a compact self-adjoint operator, the orthogonal complement of its nonzero eigenspaces is its kernel.
- [Parseval’s identity for a Hilbert basis](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): Parseval's identity for a Hilbert basis.
- [Higher interior and boundary Sobolev regularity for elliptic equations](higher-elliptic-sobolev-regularity.md): weak solutions with smooth data on a smooth domain are smooth up to the boundary.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
