# Max-information bounds for differentially private algorithms

An $\varepsilon$-differentially private algorithm on $n$ i.i.d. samples has approximate max-information $O(\varepsilon^2 n + \varepsilon\sqrt{n\log(1/\beta)})$, so tests chosen after such an analysis remain valid after a corresponding correction.

For random variables $X$ (the data) and $Y = A(X)$, the $\beta$-approximate max-information is

$$
I_\infty^{\beta}(X; Y) = \log_2\sup_{\mathcal{O}:\,\Pr[(X,Y) \in \mathcal{O}] > \beta}\frac{\Pr[(X, Y) \in \mathcal{O}] - \beta}{\Pr[(X \otimes Y) \in \mathcal{O}]},
$$

where $X \otimes Y$ is an independent pair with the same marginals.

**Theorem (Rogers-Roth-Smith-Thakkar).** If $A$ is $\varepsilon$-differentially private and $X = (X_1, \dots, X_n)$ has a product distribution, then for every $\beta \in (0,1)$,

$$
I_\infty^{\beta}(X; A(X)) \le \log_2(e)\Big( \frac{\varepsilon^{2}n}{2} + \varepsilon\sqrt{\frac{n\ln(2/\beta)}{2}} \Big) =: k .
$$

Consequently, if $A$ selects a hypothesis test and each fixed test is valid at level $\alpha$, then for $\beta < \alpha$ rejecting at the adjusted level $\alpha' = (\alpha - \beta)/2^{k}$ controls the type I error at $\alpha$ even though the test was chosen adaptively. Bounds for approximate differential privacy require additional restrictions on the parameters and are given in the source.

## Expansion

Fix an output $y$; by privacy the privacy loss $\log\frac{\Pr[A(x) = y]}{\Pr[A(x') = y]}$ changes by at most $\varepsilon$ when one coordinate changes, so under a product distribution $\log\frac{\Pr[Y = y \mid X = x]}{\Pr[Y = y]}$ is a sum of martingale differences bounded by $\varepsilon$ with mean at most $\varepsilon^2/2$ per step; the Azuma-Hoeffding inequality shows it exceeds $\varepsilon^2n/2 + \varepsilon\sqrt{n\ln(2/\beta)/2}$ with probability at most $\beta$, which bounds the approximate max-information. A good expansion adds pages for max-information, the privacy-loss martingale and the post-selection correction.

## Depends on

- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)

## Proof depends on

- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)
- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)

## Sources

- Ryan Rogers, Aaron Roth, Adam Smith, Om Thakkar, *Max-information, differential privacy, and post-selection hypothesis testing*, Proceedings of the 57th IEEE Symposium on Foundations of Computer Science (FOCS 2016) (2016), Theorems 1.3 and 3.1 and Section 5 (max-information of pure differential privacy and post-selection tests). <https://doi.org/10.1109/focs.2016.59>
