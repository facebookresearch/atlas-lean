# Cutting an eigenfunction at its nodes

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. By an eigenfunction we mean the solution representative of a nonzero $\psi\in D(H)$ with $H\psi=\lambda\psi$: $\psi$ and $\psi'$ are locally absolutely continuous and the differential equation holds almost everywhere. The essential spectrum is the spectrum with the isolated eigenvalues of finite multiplicity removed. Suppose a nonzero eigenfunction $\psi$ with eigenvalue $\lambda$ below the essential spectrum has zeros $x_1<\cdots<x_m$. Set $x_0=-\infty$, $x_{m+1}=\infty$. On each interval $(x_j,x_{j+1})$ retain $\psi$ and set it to zero elsewhere, obtaining $\eta_j$. These $m+1$ functions belong to the form domain, are nonzero and have disjoint interiors of support. For arbitrary complex coefficients they satisfy

$$h\!\left[\sum_{j=0}^m c_j\eta_j\right]=\lambda\left\|\sum_{j=0}^m c_j\eta_j\right\|_2^2.$$

This is an identity of quadratic forms; it does not use $H\eta_j$.

## Depends on

- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift $h$ by $b\|\cdot\|^2$ so the form is nonnegative, closed with form norm equivalent to the $H^1$ norm; subtract $bI$ from the represented operator.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): here $k=1$, $p=2$, in one dimension; for complex functions apply the weak-derivative definition to the real and imaginary parts.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity means this condition on every compact subinterval.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): on a nodal interval apply the formula to the product of the solution with a compactly supported smooth test, componentwise. Finite endpoint terms vanish at zeros; at an infinite end the test vanishes outside a compact set.
- [Weak derivative](../../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the test identity gives the weak derivative $1_{(x_j,x_{j+1})}\psi'$. Both the cut function and this derivative are square integrable, since $\psi\in D(H)\subset H^1(\mathbb R)$.
- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift by a constant to make the form nonnegative. Since $\psi\in D(H)$, the mixed form with first argument $\eta_j$ is $\langle\eta_j,H\psi\rangle=\lambda\|\eta_j\|_2^2$ after undoing the shift. On that interval the mixed form equals $h[\eta_j]$, and different pieces have zero mixed terms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, proof of Theorem 9.40, restriction (9.127) and the ensuing form computation, p. 254; form setting (9.118), (9.121) and the discussion after Lemma 9.33, pp. 250–251. For the solution representative see §9.1, (9.1), (9.3) and Theorem 9.1, pp. 217–218. For the essential spectrum see §4.4, p. 140. For the shifted form and its norm see Lemmas 9.32–9.33, (9.119)–(9.121), pp. 250–251.
