# Local holomorphic choice of a separated endpoint solution

On $I=(a,b)$ take real coefficients $p^{-1},q,r\in L^1_{\rm loc}(I)$ with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=r^{-1}(-(u^{[1]})'+qu)$. Solutions and their quasi-derivatives are represented by locally absolutely continuous functions, and differential equations hold almost everywhere. Let $A$ be the real separated self-adjoint realization in $L^2(I,r\,dx)$. An endpoint solution means a nonzero solution of $(\tau-z)u=0$ square integrable near the specified end and satisfying its separated boundary condition if one is needed. In the limit-circle case the condition is $W_e(v,u)=0$, where $W_e$ is the one-sided limit of $v u^{[1]}-v^{[1]}u$ and $v$ is the fixed real boundary vector defining a nonzero functional on the maximal domain; at a limit-point end there is no additional trace condition. Near every $z_0\in\rho(A)$ one can choose the left endpoint solution $u_a(z,\cdot)$ to depend holomorphically on $z$ at each fixed $x\in I$, compatibly with complex conjugation:

$$u_a(\overline z,x)=\overline{u_a(z,x)}.$$

The same holds separately for $u_b$ at the right endpoint. For nonreal $z_0$ the choice is understood on conjugate neighborhoods of $z_0$ and $\overline{z_0}$. This is a local normalization, not a single entire family or a normalization by both boundary conditions.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [A regular cut preserving a resolvent point](a-regular-cut-preserving-a-resolvent-point.md)
- [Closedness of the adjoint, and the closure as the double adjoint](../../../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): item 1, applied to the self-adjoint comparison operator.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): apply this to integrated polynomial approximations on the test supports.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the fixed Hilbert space pairings are continuous.
- [A resolvent pairing for the left endpoint coefficient](a-resolvent-pairing-for-the-left-endpoint-coefficient.md): choose real tests with nonzero denominator at the base parameter: on each side some real or imaginary component of the nonzero solution has fixed nonzero sign on a small interior interval. The denominator then remains nonzero nearby. The normalized coefficient is a quotient of holomorphic functions. The equation, boundary pair and tests are real, and conjugation intertwines the resolvents at $z$ and $\overline z$.
- [Entire spectral dependence for prescribed interior data](entire-spectral-dependence-for-prescribed-interior-data.md): on each compact test support the real-initial-data Volterra series converges uniformly also for the spectral parameter in compact sets, so integration against the fixed test preserves holomorphy. It supplies pointwise holomorphic continuation of the solution to every interior position.
- [A local power series and a spectral-distance bound for the resolvent of a closed operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/local-resolvent-series-and-distance-to-the-spectrum.md)

## Expansion

Check the comparison argument at the beginning of Lemma 9.8, p. 226. Keep the chosen real cut condition fixed on a resolvent neighborhood. For the left endpoint apply the pairing formula on $(a,c)$ with real trace data at $c$. Extend the resulting linear combination to the whole interval using those same initial data at the interior point $c$. For the right endpoint reflect the interval, reversing the sign of the quasi-derivative. A real cut condition also works at the conjugate parameter.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=238), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Lemma 9.8, (9.30) and its proof on p. 226; existence of endpoint solutions in Lemma 9.7, pp. 224–225; resolvent analyticity, Theorem 2.16, p. 85.
