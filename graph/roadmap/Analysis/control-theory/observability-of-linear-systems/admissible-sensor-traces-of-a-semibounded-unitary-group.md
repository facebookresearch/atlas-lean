# Admissible sensor traces of a semibounded unitary group

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, with spectrum in $[a,\infty)$, and let $E$ be its spectral resolution. Fix sensor vectors $g_1,\ldots,g_m\in H$, $m\ge1$. For an unknown state $f\in H$ the readings are complex amplitudes, **including their phases**:

$$Y_j(t)=\langle g_j,e^{-itA}f\rangle,\qquad t\in S,$$

where the inner product is linear in its second slot and $e^{-itA}=\int e^{-it\lambda}\,dE(\lambda)$ is given by the spectral calculus. The time set $S\subset\mathbb R$ is bounded, Lebesgue measurable and has positive measure; it need not contain an interval. The record is an element of $L^2(S;\mathbb C^m)$ and equality there means equality almost everywhere. Put $C=\overline{\operatorname{span}}\{E(B)g_j:B\text{ Borel},1\le j\le m\}$. The record determines exactly the component of $f$ in $C$.

There is an exact existence and minimum-norm criterion. Define a finite positive measure $\mu$ and a matrix density $G$ by

$$\mu(B)=\sum_j\|E(B)g_j\|^2,\qquad G_{ij}=\frac{d\langle g_i,E(\cdot)g_j\rangle}{d\mu}.$$

Here $G$ is a Borel measurable $m\times m$ matrix function with $\mu$-integrable entries such that $\int_BG_{ij}\,d\mu=\langle g_i,E(B)g_j\rangle$ for every Borel set $B$; it exists, is unique up to $\mu$-null sets, and is Hermitian positive semidefinite $\mu$-almost everywhere. Its pseudoinverse $G^+$ inverts $G$ on $\operatorname{ran}G$ and vanishes on $\ker G$.

For proposed $Y\in L^2(S;\mathbb C^m)$ first ask whether there are finite complex measures $\nu_j$ on $[a,\infty)$ with $Y_j(t)=\int e^{-it\lambda}\,d\nu_j(\lambda)$ almost everywhere on $S$. If so they are unique, even among measures not assumed absolutely continuous with respect to $\mu$. Then $Y$ is realizable, that is, the record of some $f\in H$, **if and only if** each $\nu_j\ll\mu$ and the vector of densities $y=(d\nu_j/d\mu)_j$ satisfies

$$ y(\lambda)\in\operatorname{ran}G(\lambda)\quad\mu\text{-a.e.},\qquad \mathcal E(y)=\int y(\lambda)^*G(\lambda)^+ y(\lambda)\,d\mu(\lambda)<\infty.$$

The minimum **squared** norm of a realizing state is $\mathcal E(y)$; the unique minimizer belongs to $C$, and every realizing state is its sum with a vector of $C^\perp$. Stability is a different question: a bound $\|f\|\le K\|Y\|_{L^2(S)}$, with one constant $K$ for all $f\in C$ and $Y$ the record of $f$, holds exactly when $\mu$ is carried by finitely many atoms. In that case $\dim C=\sum_{\lambda:\mu\{\lambda\}>0}\operatorname{rank}G(\lambda)$. If all sensors are zero, the only record is zero and $C=0$, consistent with the empty sum.

## Depends on

- [Spectral Pseudo Inverse](../../operator-theory/spectral-theory/hermitian-matrices-and-singular-values/spectral-pseudo-inverse.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Radon–Nikodym theorem for finite signed measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Jensen's formula](../../complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Expansion

A good expansion links:

- a page writing each reading as the Fourier–Stieltjes transform of the measure $B\mapsto\langle g_j,E(B)f\rangle$ on $[a,\infty)$, through [spectral integration](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md) and [the unitary exponential](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md);
- a page for boundary uniqueness: a finite complex measure on a half-line whose transform vanishes on a bounded set of positive measure is zero, using [Jensen's formula](../../complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md), [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md) and [dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md);
- a page for the closed span $C$ generated by several vectors, extending the cyclic subspace of one vector (Teschl, §3.1, (3.35), for the cyclic subspace), and showing that the record determines exactly the component in $C$;
- a page for the matrix density $G$ of the sensor spectral measures, from the [Radon–Nikodym theorem](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md), with its Hermitian positive semidefinite values;
- a page for the unitary map from $C$ onto the fields $v$ in [$L^2(\mu;\mathbb C^m)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with $v\in\operatorname{ran}G$ almost everywhere;
- a page for the realizability criterion and the minimum squared norm $\mathcal E(y)$, using the [spectral pseudo-inverse](../../operator-theory/spectral-theory/hermitian-matrices-and-singular-values/spectral-pseudo-inverse.md);
- a page for the stability bound when $\mu$ is carried by finitely many atoms, with the dimension formula for $C$;
- a page showing that no stability bound holds when $\mu$ is carried by no finite set.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=117), §3.1, (3.35), printed pp. 105–106, for the notion of the cyclic subspace generated by a vector. The main result is derived here.
