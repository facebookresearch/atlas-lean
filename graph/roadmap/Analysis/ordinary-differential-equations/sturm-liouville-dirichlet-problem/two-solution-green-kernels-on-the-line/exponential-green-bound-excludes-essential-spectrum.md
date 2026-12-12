# An exponential Green-kernel bound excludes an energy from the essential spectrum

Consider the scalar Sturm–Liouville expression $\tau u=r^{-1}(-(pu')'+qu)$ on $(a,\infty)$ in $L^2((a,\infty),r\,dx)$. Assume $1/p,q,r$ are real and locally integrable, $p,r>0$ almost everywhere, and the finite endpoint $a$ is regular (the three coefficients $1/p,q,r$ are integrable up to $a$). A solution and its quasi-derivative $pu'$ are taken in their locally absolutely continuous representatives.

Suppose at energy $z$ there is a fundamental pair $u_+,u_-$ of solutions of $\tau u=zu$ and constants $C,\alpha>0$ such that, almost everywhere on the half-line,

$$\sqrt{r(x)}\,|u_+(x)|\le C e^{-\alpha x},\qquad \sqrt{r(x)}\,|u_-(x)|\le C e^{\alpha x}.$$

Then $z$ is outside the essential spectrum of **every** self-adjoint realization of $\tau$ extending the compactly supported minimal operator. Here the essential spectrum is the spectrum after removing isolated eigenvalues of finite multiplicity. The second inequality is an upper bound; it does not say that $u_-$ grows at that rate. The pair must be linearly independent for the Green-kernel argument.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the weight belongs both in the Hilbert norm and in the endpoint estimates. Multiplication by $\sqrt r$ is the unitary identification with ordinary $L^2(dx)$.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): a self-adjoint realization includes its endpoint domain; the compactly supported restriction acts as $\tau$ on maximal-domain functions with compact support.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity gives the traces used in the interior bracket $W(f,g)=f(pg^\prime)-(pf^\prime)g$.

## Proof depends on

- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md): nonreal $z$ is outside every self-adjoint spectrum. For real $z$ we may use a real pair: take a nonzero real or imaginary component of $u_+$, then an independent component of $u_-$ if available. If both components of $u_+$ are already independent, use those two; the decaying bound also gives the growing upper bound after enlarging $C$, since $a$ is finite. In the remaining case $u_+$ is a constant phase times a real solution and independence guarantees a suitable component of $u_-$. Choose a separated realization $T$ with the left condition of $u_-$ and, if a right condition is needed, the right condition of $u_+$. The latter is square integrable there. The constant $W=W(u_+,u_-)$ is nonzero. The candidate inverse kernel is $u_-(\min(x,y))u_+(\max(x,y))/W$. Its quasi-derivative jump is $-1$, so application of $\tau-z$ to the integral against compactly supported data returns those data; the endpoint conditions hold because outside their support the output is a multiple of the corresponding endpoint solution.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): in unweighted coordinates the absolute kernel is at most $C^2 e^{-\alpha|x-y|}/|W|$. Both row and column integrals of this majorant are bounded by $M=2C^2/(\alpha|W|)$. Weighted Cauchy–Schwarz gives $|Kf(x)|^2\le M\int |K(x,y)|\,|f(y)|^2\,dy$; integrating in $x$ gives $\|Kf\|_2\le M\|f\|_2$. Hence the inverse candidate is bounded on the entire space. By density of compactly supported inputs and closedness of $T$, it is a right inverse everywhere. Surjectivity of $T-z$ at this real $z$ also gives injectivity by self-adjointness. Thus $z$ is in the resolvent of the chosen extension. Extension independence of the essential spectrum then gives the assertion for all the other realizations, not necessarily exclusion from their full spectra.

## Expansion

Attach Teschl’s separated endpoint-domain theorem and two-solution Green construction (Theorem 9.6 and Lemma 9.7, pp. 223–225), and the extension independence of the essential spectrum (Theorem 9.11, p. 229).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=242), AMS Graduate Studies in Mathematics 157 (2014), §9.2, Problem 9.6, printed p. 230. Essential-spectrum exclusion from the exponential solution estimates is posed as an exercise in Problem 9.6; the hint chooses an endpoint-adapted pair for the Green kernel. The separated boundary conditions are Theorem 9.6, (9.19)–(9.20), p. 223, the kernel is (9.27)–(9.28), p. 224, and extension independence is Theorem 9.11, p. 229. The modified Wronskian convention is (9.5)–(9.6), p. 218.
