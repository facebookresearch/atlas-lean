# Conditional error of the local average

Let $P,Q$ be covariate laws on $[0,1]$. Take $n=n_P+n_Q\ge 1$ independent labelled observations,
with $n_P,n_Q\ge 0$ drawn respectively from the source and target experiments. At each $x$ the
common conditional response law has mean $f(x)$ and variance at most $\sigma^2$, with $\sigma>0$.
Suppose $f\in\mathcal F(\beta,L)$ for $0<\beta\le 1$ and $L>0$.

For $h>0$ let $\widehat f_h$ be the uniform-kernel estimate, $N_h(x)$ the number of covariates
within distance $h$ of $x$, and $m_h(x)=\mathbb E[\widehat f_h(x)\mid X_1,\ldots,X_n]$. For each
fixed $x\in[0,1]$, almost surely its conditional squared bias and variance obey

$$
\begin{aligned}
(m_h(x)-f(x))^2 &\le \|f\|_\infty^2\mathbf 1_{\{N_h(x)=0\}} + L^2h^{2\beta},\\
\mathbb E[(\widehat f_h(x)-m_h(x))^2\mid X_1,\ldots,X_n]
&\le \sigma^2\frac{\mathbf 1_{\{N_h(x)>0\}}}{N_h(x)}.
\end{aligned}
$$

Here $\|f\|_\infty=\sup_{y\in[0,1]}|f(y)|$, and the fraction is zero for an empty neighborhood.

## Depends on

- [Target regression risk](target-risk.md)
- [Anchored Hölder class](anchored-holder-class.md)
- [Local averaging with a uniform kernel](local-average.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§2.1–2.3 and 4.1, Lemma 2(a)–(b) in the setting of Corollary 1, and Appendix A.4.
