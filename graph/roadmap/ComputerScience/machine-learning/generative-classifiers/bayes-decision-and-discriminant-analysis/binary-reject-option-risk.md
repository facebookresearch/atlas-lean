# Risk of a binary score with a reject option

Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in $\{-1,1\}$, with any joint probability law.
Fix a rejection cost $0\le d\le 1/2$ and a threshold $0\le\delta<1$.
For a measurable score $f:\mathcal X\to\mathbb R$, the action at $x$ is $b_\delta(f(x))$, where

$$
b_\delta(z)=
\begin{cases}
-1 & z<-\delta,\\
\mathrm r & -\delta\le z\le\delta,\\
1 & z>\delta.
\end{cases}
$$

A correct label costs zero, a wrong label costs one and rejection $\mathrm r$ costs $d$.
For positive-label probability $p\in[0,1]$, write the three conditional costs as

$$
c_{-1}(p)=p,\qquad c_{\mathrm r}(p)=d,\qquad c_1(p)=1-p.
$$

The risk and its optimum over measurable scores are

$$
L_{d,\delta}(f)=\mathbb P\{Yf(X)<-\delta\}+d\,\mathbb P\{|f(X)|\le\delta\},
\qquad L_d^*=\inf_g L_{d,\delta}(g).
$$

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Related topics

- [Chow's optimal reject rule and error-reject tradeoff](chow-optimal-reject-rule.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, pp. 1823–1824, (1) and the discussion before (2); §2, p. 1827, definitions before Proposition 4.
