# Generalized hinge loss for classification with rejection

For a rejection cost $0<d\le 1/2$, put $a=(1-d)/d$. The generalized hinge loss at margin $u\in\mathbb R$ is

$$
\phi_d(u)=
\begin{cases}
1-au & u<0,\\
1-u & 0\le u<1,\\
0 & u\ge 1.
\end{cases}
$$

For a feature $X$ in a measurable space $\mathcal X$ and a label $Y\in\{-1,1\}$ with any joint probability law,
the risk of a measurable score $f:\mathcal X\to\mathbb R$ and the optimal risk are

$$
L_{\phi_d}(f)=\mathbb E[\phi_d(Yf(X))],\qquad L_{\phi_d}^*=\inf_g L_{\phi_d}(g),
$$

where $g$ ranges over all such scores. The expectation is nonnegative and may be infinite.

## Depends on

- [Risk of a binary score with a reject option](binary-reject-option-risk.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, p. 1825, the case $d=1/2$; §2, pp. 1825–1826, definition before Proposition 1, Proposition 1 and Theorem 2.
