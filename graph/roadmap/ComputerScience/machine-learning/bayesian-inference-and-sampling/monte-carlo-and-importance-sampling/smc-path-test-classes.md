# Recursive moment conditions for sequential Monte Carlo path tests

For the sequential Monte Carlo sampler write $B_1=\eta_1$ and, for $2\le s\le p$, let $B_s$ be the path density obtained by appending one proposal to the preceding path target:

$$
B_s(x_{1:s})=P_{s-1}(x_{1:s-1})K_s(x_{s-1},x_s).
$$

Put $v_s=P_s/B_s$ on the support of $B_s$. For a measurable real test $h$ on $E^s$, define the weighted transition for $s\ge2$ by

$$
(D_sh)(x_{1:s-1})=\int_E K_s(x_{s-1},y)v_s(x_{1:s-1},y)h(x_{1:s-1},y)\,dy.
$$

Functions integrated against probability laws are taken up to null sets of the corresponding laws. The operators act on tests for which the integrals exist almost everywhere. Write $D_{k+1:n}=D_{k+1}\circ\cdots\circ D_n$, with $D_{n+1:n}$ the identity.

Use Chopin’s scalar test classes $\Phi_s$ on paths. For $s\ge2$, membership of a measurable $h:E^s\to\mathbb R$ requires both

$$
\int_{E^s}|v_sh|^{2+\delta}\,B_s\,dx_{1:s}<\infty\quad\text{for some }\delta>0,
\qquad D_sh\in\Phi_{s-1}.
$$

These two conditions define $\Phi_s$ recursively; $dx_{1:s}$ denotes product reference measure. Use one of the following starts throughout:

- With initial draws from the target ($\eta_1=\pi_1$), take time one as the initial sample. Then $\Phi_1$ consists of square-integrable tests under $\pi_1$.
- With a general proposal $\eta_1$, index time zero by the empty path, with both laws the unit mass there and initial class all real constants. The first transition draws from $\eta_1$. Use the displayed moment condition at $s=1$ with $v_1=\pi_1/\eta_1$ and $B_1=\eta_1$; the preceding test is the constant $\int_E v_1 h\,\eta_1\,dx$.

## Depends on

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)

## Proof depends on

None.

## Sources

- N. Chopin, [*Central limit theorem for sequential Monte Carlo methods and its application to Bayesian inference*](https://arxiv.org/pdf/math/0508594v1), Ann. Statist. 32 (2004), no. 6, 2385–2411, published article read in its IMS electronic reprint arXiv:math/0508594v1 (reprint pagination), §§2.1–2.3, pp. 4–7, increasing path space (2), initial class and recursion (6); p. 9, (9)–(10) for the operators.
- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §3.1, pp. 416–417, path targets; §3.4, Proposition 2, p. 423, Chopin integrability alternative; Appendix A.2, (43)–(44), normalized weights and composition.
