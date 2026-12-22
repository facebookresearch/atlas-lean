# An exponential Green-kernel bound excludes an energy from the essential spectrum

Consider the scalar Sturm–Liouville expression $\tau u=r^{-1}(-(pu')'+qu)$ on $(a,\infty)$ in $L^2((a,\infty),r\,dx)$. Assume $1/p,q,r$ are real and locally integrable, $p,r>0$ almost everywhere, and the finite endpoint $a$ is regular (the three coefficients $1/p,q,r$ are integrable up to $a$). A solution and its quasi-derivative $pu'$ are taken in their locally absolutely continuous representatives.

Suppose at energy $z$ there is a fundamental pair $u_+,u_-$ of solutions of $\tau u=zu$ and constants $C,\alpha>0$ such that, almost everywhere on the half-line,

$$\sqrt{r(x)}\,|u_+(x)|\le C e^{-\alpha x},\qquad \sqrt{r(x)}\,|u_-(x)|\le C e^{\alpha x}.$$

Then $z$ is outside the essential spectrum of **every** self-adjoint realization of $\tau$ extending the compactly supported minimal operator. Here the essential spectrum is the spectrum after removing isolated eigenvalues of finite multiplicity. The second inequality is an upper bound; it does not say that $u_-$ grows at that rate. The pair must be linearly independent for the Green-kernel argument.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the weight belongs both in the Hilbert norm and in the endpoint estimates. Multiplication by $\sqrt r$ is the unitary identification with ordinary $L^2(dx)$.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): a self-adjoint realization includes its endpoint domain; the compactly supported restriction acts as $\tau$ on maximal-domain functions with compact support.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity gives the traces used in the interior bracket $W(f,g)=f(pg^\prime)-(pf^\prime)g$.
- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the spectrum and eigenvalues of a self-adjoint realization, which is closed and densely defined in the separable space $L^2((a,\infty),r\,dx)$.

## Proof depends on

- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): a self-adjoint realization is closed; the right-inverse step of the proof uses this.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): it gives the row-and-column bound that makes the inverse candidate built from the Green kernel bounded on the whole space.

## Expansion

Attach Teschl’s separated endpoint-domain theorem and two-solution Green construction (Theorem 9.6 and Lemma 9.7, pp. 223–225), and the extension independence of the essential spectrum (Theorem 9.11, p. 229).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=242), AMS Graduate Studies in Mathematics 157 (2014), §9.2, Problem 9.6, printed p. 230. Essential-spectrum exclusion from the exponential solution estimates is posed as an exercise in Problem 9.6; the hint chooses an endpoint-adapted pair for the Green kernel. The separated boundary conditions are Theorem 9.6, (9.19)–(9.20), p. 223, the kernel is (9.27)–(9.28), p. 224, and extension independence is Theorem 9.11, p. 229. The modified Wronskian convention is (9.5)–(9.6), p. 218.
