# Robustness may be at odds with accuracy

There are data distributions on which every classifier with standard accuracy near one has robust accuracy near zero, so adversarial robustness and standard accuracy can be at odds regardless of sample size.

**Theorem (robustness may be at odds with accuracy).** For $p \in [\tfrac12, 1)$, $\eta > 0$ and $d \ge 1$, let $\mathcal{D}$ draw $y$ uniformly from $\{-1, +1\}$, a robust feature $x_1$ equal to $y$ with probability $p$ and to $-y$ with probability $1 - p$, and non-robust features $x_2, \dots, x_{d+1}$ i.i.d. $N(\eta y, 1)$, all conditionally independent given $y$. The robust accuracy of a classifier $f$ against $\ell_\infty$ perturbations of radius $\varepsilon$ is $\Pr_{(x, y) \sim \mathcal{D}}\bigl( f(x + \Delta) = y \text{ for all } \|\Delta\|_\infty \le \varepsilon \bigr)$.

1. With $\eta \ge 3/\sqrt d$, the averaging classifier $f(x) = \operatorname{sign}\bigl( \sum_{j = 2}^{d+1} x_j \bigr)$ has standard accuracy greater than $99\%$.
2. For every $\delta \in (0, 1)$ and every $\varepsilon \ge 2\eta$, every classifier that attains standard accuracy at least $1 - \delta$ on $\mathcal{D}$ has robust accuracy at most

$$
\frac{p}{1 - p} \, \delta .
$$

In particular, since $p < 1$, robust accuracy tends to zero as standard accuracy tends to one.
3. The bound in item 2 is attained at $\delta = 1 - p$ when $2\eta \le \varepsilon < 1$: the classifier $\operatorname{sign}(x_1)$ has standard accuracy $p$ and robust accuracy $p$, because a perturbation of size less than $1$ cannot change the sign of $x_1 = \pm 1$. For $\varepsilon \ge 1$ the adversary can flip $x_1$ as well and this classifier has robust accuracy $0$, so tightness is claimed only for $\varepsilon < 1$.

## Expansion

An $\ell_\infty$ perturbation of size $2\eta$ shifts every non-robust feature from $N(\eta y, 1)$ to $N(-\eta y, 1)$, so it can make an example of label $y$ look exactly like an example of label $-y$ in the non-robust coordinates; a classifier that is accurate must rely on the non-robust features, and on the event where it does, the adversary can flip its prediction. A coupling between the clean distribution of one class and the perturbed distribution of the other gives the factor $p/(1-p)$. Pages needed: the shifted-Gaussian coupling, the accuracy decomposition by the value of $x_1$, and the Gaussian tail bound for the averaging classifier.

## Depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Proof depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Sources

- D. Tsipras, S. Santurkar, L. Engstrom, A. Turner and A. Madry, *Robustness may be at odds with accuracy*, International Conference on Learning Representations (ICLR 2019), 2019; numbering of arXiv:1805.12152v5, Theorem 2.1. <https://arxiv.org/abs/1805.12152v5>
