# When a vanishing point derivative is a core for a power of the free operator

Let $A=I-d^2/dx^2$ on $L^2(\mathbb R;\mathbb C)$ with domain $H^2(\mathbb R)$. Within the Schwartz functions impose one condition, $\mathcal D=\{f\in\mathcal S(\mathbb R): f'(0)=0\}$. For $\theta\ge0$ the graph closure of this subspace in $D(A^\theta)$ is

$$
\overline{\mathcal D}^{\,\|\cdot\|_{A^\theta}}=
\begin{cases}
D(A^\theta),&0\le\theta\le 3/4,\\
\{f\in D(A^\theta): f'(0)=0\},&\theta>3/4.
\end{cases}
$$

In the second line the derivative is that of the continuously differentiable representative, and the subspace has complex codimension one. In particular $\mathcal D$ is a form core for $A$ but not an operator core for $A$. At the critical power the subspace is still a core: imposing the condition on test functions does **not** give a continuous point derivative on the completed domain.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): an operator core means a linear subspace dense in the domain for the norm $(\|f\|_2^2+\|A^\theta f\|_2^2)^{1/2}$.
- [Fourier multiplier on its maximal $L^2$ domain](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): in the unitary angular-frequency convention $A^\theta$ multiplies by $(1+p^2)^\theta$ after Fourier transformation. Since this symbol is at least one, its output norm alone is equivalent to the graph norm.

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the form norm of $A$ is the graph norm of $A^{1/2}$. Thus the two core claims follow from the cases $\theta=1/2$ and $\theta=1$ of the closure formula.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): apply smooth compact-support density in the frequency variable with the measure $(1+p^2)^{2\theta}\,dp$, finite on compact sets, to real and imaginary parts. The inverse transforms of these test functions are Schwartz (integrate by parts arbitrarily often), so the unrestricted Schwartz space is dense in the power domain.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Fourier inversion on test functions gives $L(f)=f^\prime(0)=(2\pi)^{-1/2}\int ip\widehat f(p)\,dp$. In the power norm its Cauchy–Schwarz bound uses $J=\int_{\mathbb R}p^2(1+p^2)^{-2\theta}\,dp$, finite exactly when $2-4\theta<-1$. In this range both $\widehat f$ and $p\widehat f$ are integrable for every domain vector, by the same inequality. Inverting and differentiating gives the asserted representative and the trace extends continuously. Take a Schwartz $v$ with $L(v)=1$, for example $v(x)=xe^{-x^2}$. If $L(f)=0$, approximate $f$ by Schwartz $g_j$ and subtract $L(g_j)v$; this proves density in the kernel. Since $L(v)=1$, the kernel is a hyperplane.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../../harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): when $J=\infty$, take smooth cutoffs $0\le\chi_R\le1$ equal to one on $[-R,R]$ and zero outside $[-2R,2R]$. Choose $h_R$ with compactly supported smooth transform $-ip(1+p^2)^{-2\theta}\chi_R(p)$. Then $L(h_R)=J_R/\sqrt{2\pi}$ where $J_R=\int p^2(1+p^2)^{-2\theta}\chi_R(p)\,dp\to\infty$. At $\theta=3/4$ already the integral on $[1,R]$ diverges logarithmically. By the Fourier isometry and $\chi_R^2\le\chi_R$, $\|A^\theta h_R\|_2^2\le J_R$. Dividing by $L(h_R)$ therefore produces Schwartz functions with unit derivative at zero and graph norm tending to zero. Subtract $L(g)h_R/L(h_R)$ from any Schwartz $g$ to approximate it by members of $\mathcal D$; the preceding density gives the whole domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=206), AMS Graduate Studies in Mathematics 157 (2014), §7.2, (7.19)–(7.20), printed p. 194, and Lemma 7.13 and Theorem 7.14, p. 196; §7.3, (7.31)–(7.32), p. 198. Section 2.3, Problems 2.15–2.16, p. 83, relates the free form and operator domains and asks for the operator-core to form-core implication. The single derivative constraint, exact power threshold and cutoff construction at equality are deductions here.
