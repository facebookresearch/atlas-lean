# Moment multicalibration and multicalibrated prediction intervals

For any rich family of overlapping groups, one can efficiently learn mean and higher-moment predictors that are jointly multicalibrated, yielding prediction intervals with valid coverage on every group simultaneously.

Let $(X, Y)$ have a joint law with $Y \in [0,1]$, $\mathcal{G}$ a finite collection of groups (subsets of the feature space), $k \ge 2$ even, and $(\mu, m) : X \to [0,1]^2$ a predictor of the conditional mean and $k$-th central moment, taking finitely many values (after the source's discretization into buckets). The predictor is $(\alpha, \beta)$-moment multicalibrated if for every $G \in \mathcal{G}$ and every value pair $(u, v)$ whose event $E = \{X \in G, \mu(X) = u, m(X) = v\}$ has probability at least $\gamma$, $|\mathbb{E}[Y \mid E] - u| \le \alpha$ and $\mathbb{E}[(Y - \mathbb{E}[Y \mid E])^k \mid E] \le v + \beta$.

**Theorem (Jung-Lee-Pai-Roth-Vohra).** (i) From polynomially many samples (in $|\mathcal{G}|$, $1/\alpha$, $1/\beta$, $1/\gamma$ and $\log(1/\delta')$) the source's iterative algorithm outputs, with probability at least $1 - \delta'$, an $(\alpha, \beta)$-moment multicalibrated predictor. (ii) For such a predictor and any $\delta \in (0,1)$, on every event $E$ as above,

$$
\Pr\Big( |Y - u| > \alpha + \Big(\frac{v + \beta}{\delta}\Big)^{1/k} \,\Big|\, E \Big) \le \delta ,
$$

so the intervals $\mu(X) \pm \big(\alpha + ((m(X) + \beta)/\delta)^{1/k}\big)$ have conditional coverage at least $1 - \delta$ on each such event, and coverage at least $1 - \delta - (\text{mass of buckets below } \gamma \text{ within } G)/\Pr(G)$ on each group $G$.

## Expansion

Part (ii) follows from $|Y - u| \le |Y - \mathbb{E}[Y \mid E]| + \alpha$ and the conditional Markov inequality applied to the nonnegative even moment $(Y - \mathbb{E}[Y \mid E])^k$; even $k$ is essential, since an odd central moment can vanish for a fair coin and give zero-width intervals. Part (i) is a boosting-style procedure that repeatedly finds a group and bucket where the mean or moment condition fails and corrects the predictions there, with a potential argument bounding the number of rounds. A good expansion adds pages for bucketed moment predictors and the coverage derivation.

## Depends on

- [Multicalibrated predictors](../multicalibrated-predictor.md)
- [Multicalibration by iterated level-set corrections terminates quickly](../multicalibration-iterative-algorithm.md)

## Proof depends on

- [Multicalibration by iterated level-set corrections terminates quickly](../multicalibration-iterative-algorithm.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- Christopher Jung, Changhwa Lee, Mallesh M. Pai, Aaron Roth, Rakesh Vohra, *Moment multicalibration for uncertainty estimation*, Proceedings of the 34th Conference on Learning Theory, PMLR 134 (2021), Theorems 3.3 and 4.3 (moment multicalibration and multicalibrated prediction intervals). [https://proceedings.mlr.press/v134/jung21a.html](https://proceedings.mlr.press/v134/jung21a.html)
