# Conditional-resampling estimator of the chain-ladder prediction error

Let $X_{k,j}$ be cumulative payments of accident year $k = 1, \dots, K$ after development year $j = 0, \dots, J$, where $X_{k,0}$ is a given initial amount (the source suggests the premium of accident year $k$), observed on the upper trapezoid $\mathcal D_K$ $= \{X_{k,j} : 1 \le k \le K,\ 1 \le j \le \min(J, K - k + 1)\}$, so the last observation of year $k$ is at $k^* = K - k + 1$. The chain-ladder consistent time series model assumes that accident years are independent and

$$X_{k,j} = f_{j-1} X_{k,j-1} + \sigma_{j-1}\sqrt{X_{k,j-1}}\,\varepsilon_{k,j}, \qquad 1 \le j \le J,$$

with constants $f_{j-1}$ and $\sigma_{j-1} > 0$ and independent $\varepsilon_{k,j}$ with $\mathbb E[\varepsilon_{k,j}] = 0$ and $\mathbb E[\varepsilon_{k,j}^2] = 1$. With $S_{j-1} = \sum_{k=1}^{K-j+1} X_{k,j-1}$, the chain-ladder factors are $\hat f_{j-1} = \sum_{k=1}^{K-j+1} X_{k,j}/S_{j-1}$, the variance parameters are estimated by

$$\hat\sigma^2_{j-1} = \frac{1}{K-j}\sum_{k=1}^{K-j+1} X_{k,j-1}\bigl(X_{k,j}/X_{k,j-1} - \hat f_{j-1}\bigr)^2,$$

and $\hat X_{k,j} = X_{k,k^*} \hat f_{k^*} \cdots \hat f_{j-1}$.

The conditional-resampling estimator of the conditional mean square error of prediction of a single accident year is

$$\widehat{\mathbb E}\bigl[(\hat X_{k,j} - X_{k,j})^2 \bigm| \mathcal D_K\bigr] = \hat X_{k,j}^2 \sum_{l=k^*}^{j-1} \frac{\hat\sigma_l^2}{\hat X_{k,l}\, \hat f_l^2} + X_{k,k^*}^2 \Bigl(\prod_{l=k^*}^{j-1}\Bigl(\hat f_l^2 + \frac{\hat\sigma_l^2}{S_l}\Bigr) - \prod_{l=k^*}^{j-1} \hat f_l^2\Bigr),$$

the first term estimating the process variance and the second the conditional estimation error. The conditionally resampled factors are $\hat f^{\mathcal D_K}_{j-1} = \sum_k Z_{k,j}/S_{j-1}$, factors recomputed from resampled observations $Z_{k,j}$ $= f_{j-1} X_{k,j-1}$ $+ \sigma_{j-1}\sqrt{X_{k,j-1}}\,\tilde\varepsilon_{k,j}$, with $\tilde\varepsilon_{k,j}$ independent copies of $\varepsilon_{k,j}$ and the observed $X_{k,j-1}$ kept fixed.

## Depends on

- [Factor](../../chain-ladder-completion-of-a-run-off-triangle/factor.md): chain-ladder factors.
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): independent accident years and errors.
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): moment assumptions on the errors.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Buchwalder, H. Bühlmann, M. Merz and M. V. Wüthrich, "The mean square error of prediction in the chain ladder reserving method (Mack and Murphy revisited)", *ASTIN Bulletin* 36(2):521–542, 2006, <https://doi.org/10.2143/AST.36.2.2017933>, Section 2 (time series model (T1)–(T2)), Section 3 ((3.2)), Section 4.1 (Approach 3, (T1')–(T2'), (4.17)–(4.22)) and Result 4.1, formula (4.25).
