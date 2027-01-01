# A Bayes score for both rejection and generalized hinge loss

Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in $\{-1,1\}$, with any joint probability law.
Let $\eta:\mathcal X\to[0,1]$ be a measurable version of $x\mapsto\mathbb P(Y=1\mid X=x)$. For $0<d\le 1/2$ set

$$
f_d^*(x)=
\begin{cases}
-1 & \eta(x)<d,\\
0 & d\le\eta(x)\le 1-d,\\
1 & \eta(x)>1-d.
\end{cases}
$$

For every $0\le\delta<1$, this score minimizes both the reject-option risk $L_{d,\delta}$ and the
generalized hinge risk $L_{\phi_d}$ over all measurable scores $\mathcal X\to\mathbb R$.
The decision rejects at either posterior boundary, where a label and rejection tie. The minimum risks satisfy

$$
L_d^*=L_{d,\delta}(f_d^*)=\mathbb E\min\{\eta(X),d,1-\eta(X)\}
=d\,L_{\phi_d}(f_d^*)=d\,L_{\phi_d}^*.
$$

For $0<d<1/2$ one may also break each tie the other way. The score with value $-1$ where $\eta(x)=d$, value $1$ where
$\eta(x)=1-d$ and value $f_d^*(x)$ elsewhere has the same two minimum risks. For $0<\delta<1$ its decision rejects exactly
when $d<\eta(x)<1-d$, as in [Chow's posterior threshold rule](chow-posterior-threshold.md).

## Depends on

- [Risk of a binary score with a reject option](binary-reject-option-risk.md)
- [Generalized hinge loss for classification with rejection](generalized-hinge-loss.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Minimum of the conditional generalized hinge risk](conditional-generalized-hinge-minimum.md)
- [Conditional risk identities for classification with rejection](reject-option-conditional-risk-identities.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, (1)–(2) and the Bayes risk, p. 1824; §2, Proposition 1 and its proof, pp. 1825–1826.
