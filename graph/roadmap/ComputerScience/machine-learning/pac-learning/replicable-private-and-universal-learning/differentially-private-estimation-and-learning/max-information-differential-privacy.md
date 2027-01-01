# Max-information bounds for differentially private algorithms

An $\varepsilon$-differentially private algorithm on $n$ i.i.d. samples has approximate max-information $O(\varepsilon^2 n + \varepsilon\sqrt{n\log(1/\beta)})$, so tests chosen after such an analysis remain valid after a corresponding correction.

For random variables $X$ (the data) and $Y = A(X)$, the $\beta$-approximate max-information is

$$
I_\infty^{\beta}(X; Y) = \log_2\sup_{\mathcal{O}:\,\Pr[(X,Y) \in \mathcal{O}] > \beta}\frac{\Pr[(X, Y) \in \mathcal{O}] - \beta}{\Pr[(X \otimes Y) \in \mathcal{O}]},
$$

where $X \otimes Y$ is an independent pair with the same marginals.

**Theorem (Dwork and coauthors, as cited by Rogers-Roth-Smith-Thakkar).** If $A$ is $\varepsilon$-differentially private and $X = (X_1, \dots, X_n)$ has a product distribution, then for every $\beta \in (0,1)$,

$$
I_\infty^{\beta}(X; A(X)) \le \log_2(e)\Big( \frac{\varepsilon^{2}n}{2} + \varepsilon\sqrt{\frac{n\ln(2/\beta)}{2}} \Big) =: k .
$$

Consequently, if $A$ selects a hypothesis test and the p-value of each fixed test is superuniform under its null hypothesis ($\Pr[p \le t] \le t$ for all $t$), then for $\beta < \alpha$ rejecting when the p-value is at most the adjusted level $\alpha' = (\alpha - \beta)/2^{k}$ controls the type I error at $\alpha$ even though the test was chosen adaptively. Bounds for approximate differential privacy require additional restrictions on the parameters and are given in the source.

## Expansion

Fix an output $y$ and write $\log\frac{\Pr[Y = y \mid X = x]}{\Pr[Y = y]}$ (with densities with respect to a dominating measure when $Y$ is not discrete) as the sum over $i$ of the conditional log-likelihood ratios $\log\frac{\Pr[Y = y \mid x_1, \dots, x_i]}{\Pr[Y = y \mid x_1, \dots, x_{i-1}]}$. By privacy and the product distribution, the $i$-th ratio ranges over an interval of length at most $\varepsilon$ as $x_i$ varies, and its conditional mean given $y$ and the past is at most $\varepsilon^2/2$. That mean need not be zero, so the ratios need not be martingale differences; subtract this predictable drift first. The Azuma-Hoeffding inequality for the centred sum then shows that the logarithm exceeds $\varepsilon^2n/2 + \varepsilon\sqrt{n\ln(2/\beta)/2}$ with probability at most $\beta$, which bounds the approximate max-information. A good expansion adds pages for max-information, the privacy-loss martingale and the post-selection correction.

## Depends on

- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)

## Proof depends on

- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)
- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)

## Sources

- Ryan Rogers, Aaron Roth, Adam Smith, Om Thakkar, *Max-information, differential privacy, and post-selection hypothesis testing*, Proceedings of the 57th IEEE Symposium on Foundations of Computer Science (FOCS 2016) (2016), in the numbering of the first version of its preprint Theorem 1.4 (pure differential privacy, credited there to Dwork and coauthors), Theorem 1.3 (post-selection testing) and Theorem 3.1 (approximate differential privacy); the original paper of Dwork and coauthors is cited through it and was not read. <https://doi.org/10.1109/focs.2016.59>
