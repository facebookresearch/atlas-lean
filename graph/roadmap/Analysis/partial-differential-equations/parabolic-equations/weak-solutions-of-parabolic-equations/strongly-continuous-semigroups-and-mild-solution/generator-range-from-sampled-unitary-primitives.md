# Positive-density observations of a forced unitary evolution detect the generator range

Let $A:D(A)\subseteq H\to H$ be self-adjoint on a separable complex Hilbert space. For a constant forcing vector $x\in H$, let

$$
 u(t)=\int_0^t e^{-i(t-r)A}x\,dr,\qquad t\ge0,
$$

be the zero-initial-data mild solution of $u'=-iAu+x$. Let $T_k\to\infty$ and take arbitrary Lebesgue measurable sets $E_k\subseteq[0,T_k]$ of positive length with $|E_k|/T_k\to\delta\in(0,1]$. Write $J_k=|E_k|^{-1}\int_{E_k}\|u(t)\|^2dt$. Then $\liminf_k J_k<\infty$ if and only if $x\in\operatorname{Ran} A$ (the actual range, not its closure). Outside the range $J_k\to+\infty$.

When $x\in\operatorname{Ran} A$, write $y$ for the unique solution of $Ay=x$ orthogonal to $\ker A$. It is the preimage of least norm. With $L_\delta=2(1-\sin(\pi\delta)/(\pi\delta))$ and $U_\delta=2(1+\sin(\pi\delta)/(\pi\delta))$, one has

$$
 L_\delta\|y\|^2\le\liminf_k J_k\le\limsup_k J_k\le U_\delta\|y\|^2.
$$

Both factors are sharp for each $\delta$, already with a single nonzero spectral frequency, that is, when the spectral measure $S\mapsto\|P(S)x\|^2$ of $x$, for the spectral resolution $P$ of $A$, is concentrated at one nonzero point. In particular at density one the sampled mean converges to $2\|y\|^2$. The sets of times need not be intervals, nested, or chosen independently of the observed response.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The Duhamel integrand is integrable](interval-integrable-duhamel-integrand.md)
- [The Duhamel term is continuous](continuous-duhamel.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Expansion

A good expansion links:

- A page stating that the Duhamel primitive $u(t)=\int_0^t e^{-isA}x\,ds$ has $\|u(t)\|^2=t^2\|P(\{0\})x\|^2+\int_{\lambda\ne0}(2-2\cos t\lambda)\lambda^{-2}\,d\mu_x(\lambda)$, where $\mu_x(S)=\|P(S)x\|^2$.
- A page stating that $x\in\operatorname{Ran}A$ exactly when $P(\{0\})x=0$ and $\int_{\lambda\ne0}\lambda^{-2}\,d\mu_x<\infty$, this integral then being the squared norm of the least-norm preimage.
- A page stating that a Lebesgue measurable $E\subseteq[0,\infty)$ of finite length $m$ has $\int_E t^2\,dt\ge m^3/3$.
- A page stating that, for fixed real $\lambda\ne0$ and measurable $E_k\subseteq[0,T_k]$ of positive length with $T_k\to\infty$ and $|E_k|/T_k\to\delta\in(0,1]$, the mean of $2-2\cos(\lambda t)$ over $E_k$ has lower limit at least $L_\delta$ and upper limit at most $U_\delta$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed p. 145, for strong continuity and unitarity of the spectral group $e^{-itA}$ on a separable Hilbert space, which give the integral defining $u$ its meaning. The main result is derived here.
