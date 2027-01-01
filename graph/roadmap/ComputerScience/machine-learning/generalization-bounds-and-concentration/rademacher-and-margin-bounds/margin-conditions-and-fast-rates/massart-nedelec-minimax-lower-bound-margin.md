# Massart-Nedelec minimax lower bound for classification under Massart noise

Under Massart's bounded-noise condition with margin $h \in (0, 1]$, no classifier built from $n$ observations has worst-case expected excess risk below a constant times $\min(\sqrt{d/n}, d/(nh))$ over a VC class of dimension $d$ with $2 \le d \le n$. Under the measurability conditions below, empirical risk minimization attains this up to a logarithm.

Let $\mathcal{S}$ be a class of measurable subsets of $\mathcal{X}$ with VC dimension $d \ge 2$, and for $h \in (0, 1]$ let $\mathcal{P}(h, \mathcal{S})$ be the set of distributions of $(X, Y) \in \mathcal{X} \times \{0,1\}$ whose regression function $\eta(x) = \Pr(Y = 1 \mid X = x)$ satisfies $|2\eta(X) - 1| \ge h$ almost surely and whose Bayes classifier $\mathbf{1}[\eta \ge 1/2]$ is the indicator of a set in $\mathcal{S}$. For a classifier $\hat s$ built from $n$ i.i.d. pairs let $\ell(s^\star, \hat s)$ be its excess classification risk.

**Theorem (Massart-Nedelec).** There is an absolute constant $c > 0$ such that for all $n \ge d$,

$$
\inf_{\hat s}\sup_{P \in \mathcal{P}(h, \mathcal{S})}\mathbb{E}_P\,\ell(s^\star, \hat s) \ge \begin{cases} c\,\dfrac{d}{nh}, & h \ge \sqrt{d/n}, \\[2mm] c\,\sqrt{\dfrac{d}{n}}, & h < \sqrt{d/n}, \end{cases}
$$

the infimum over all classifiers measurable in the sample (in both regimes the bound is at most $c\sqrt{d/n} \le c$). Correspondingly, under the usual measurability conditions on the minimizer and on the empirical process over $\mathcal{S}$, empirical risk minimization attains $O\big(\frac{d}{nh}(1 + \log\frac{nh^2}{d})\big)$ when $h \ge \sqrt{d/n}$ and $O(\sqrt{d/n})$ otherwise, so the minimax rate under the margin condition is $\min\{\sqrt{d/n}, d/(nh)\}$ up to a logarithmic factor.

## Expansion

Choose $d$ points shattered by $\mathcal{S}$ (more precisely $d - 1$ informative points plus one point carrying the remaining mass), put $h' = \max(h, \sqrt{d/n})$ and mass of order $1/(nh'^2)$ on each, and index distributions by $\{0,1\}^{d-1}$ with $\eta = (1 \pm h')/2$ on the points. Excess risk decomposes coordinatewise, and the squared Hellinger distance between neighboring hypotheses is at most of order $n\,w\,h'^2$ for point mass $w$ (their Kullback-Leibler divergence is infinite when $h' = 1$), so Assouad's lemma yields the bound. A good expansion adds pages for the Massart margin class and the hypercube construction.

## Depends on

- [Fast excess-risk rates for Lipschitz and low-noise losses](../localized-rademacher-and-fast-rates/fast-excess-risk-rates-under-bernstein-condition.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Assouad's lemma for one deterministic estimator](../../../../../Probability/statistical-estimation/minimax-lower-bounds/mul-one-sub-le-four-mul-i-sup.md)
- [Fast excess-risk rates for Lipschitz and low-noise losses](../localized-rademacher-and-fast-rates/fast-excess-risk-rates-under-bernstein-condition.md)

## Sources

- Pascal Massart, Elodie Nedelec, *Risk bounds for statistical learning*, Annals of Statistics 34(5) (2006), Theorem 4 (minimax lower bound under the margin condition), Section 2.3. <https://doi.org/10.1214/009053606000000786>
