# Kersting's stable limit law for the total length of Beta-coalescent trees

For the $\mathrm{Beta}(2-\alpha,\alpha)$-coalescent with $1 \lt \alpha \lt 2$, the total tree length grows like $c_1n^{2-\alpha}$, with left-skewed $\alpha$-stable fluctuations below the golden ratio and fluctuations of order one above it.

Let $1 \lt \alpha \lt 2$ and let $\Lambda(dt) = t^{1-\alpha}(1-t)^{\alpha-1}dt/(\Gamma(2-\alpha)\Gamma(\alpha))$. For the $\Lambda$-coalescent started from $n$ blocks let $0 = T_0 \lt T_1 \lt \dots \lt T_{\tau_n}$ be its merger times and $X_i$ the number of blocks after $i$ mergers, and let $L_n = \sum_{i=0}^{\tau_n-1}X_i(T_{i+1}-T_i)$ be the total length up to absorption. Let $\varsigma$ be $\alpha$-stable with $\mathbb E[\varsigma] = 0$, $P(\varsigma \gt x) = o(x^{-\alpha})$ and $P(\varsigma \lt -x) \sim x^{-\alpha}$, and set $c_1 = \Gamma(\alpha)\alpha(\alpha-1)/(2-\alpha)$, $c_2 = \Gamma(\alpha)\alpha(\alpha-1)^{1+1/\alpha}/\Gamma(2-\alpha)^{1/\alpha}$.

**Theorem (Kersting, 2012).** If $1 \lt \alpha \lt (1+\sqrt5)/2$, so that $1 + \alpha - \alpha^2 \gt 0$, then

$$
\frac{L_n - c_1\,n^{2-\alpha}}{n^{1/\alpha + 1 - \alpha}} \xrightarrow{\ d\ } \frac{c_2\,\varsigma}{(1+\alpha-\alpha^2)^{1/\alpha}} \qquad (n \to \infty).
$$

At the golden ratio $\alpha = (1+\sqrt5)/2$ the same centring gives $(L_n - c_1n^{2-\alpha})/(\log n)^{1/\alpha} \to c_2\varsigma$ in distribution, and for $(1+\sqrt5)/2 \lt \alpha \lt 2$ the difference $L_n - c_1n^{2-\alpha}$ itself converges in distribution to a nondegenerate random variable.

## Depends on

- [The Beta-coalescent measure on the unit interval](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/beta-lambda.md)
- [Total branch length of a coalescent genealogy](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md)

## Proof depends on

- [Closed form of the Beta-coalescent rates](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/merger-rate-beta-lambda.md)
- [Functional limit theorem in $D([0,1])$ for domains of attraction of stable laws](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/stable-functional-limit-theorem-in-skorokhod-space.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Beta coalescent, its merger rates, its embedded jump chain and the definition of $L_n$ up to absorption.
2. The point process of block counts seen downwards from infinity, its coupling with the chain started from $n$ and with a stationary renewal process with regularly varying steps.
3. A stable limit theorem for the reversed sum, identification of $c_1$, $c_2$ and the factor $(1+\alpha-\alpha^2)^{-1/\alpha}$, and the separate treatment of the golden-ratio and supercritical cases.

## Sources

- [Kersting, *The asymptotic distribution of the length of Beta-coalescent trees*, The Annals of Applied Probability (2012)](https://doi.org/10.1214/11-AAP827)
