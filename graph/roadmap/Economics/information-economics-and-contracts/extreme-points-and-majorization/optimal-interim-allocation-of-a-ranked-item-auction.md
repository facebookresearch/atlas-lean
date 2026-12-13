# Optimal interim allocation of a ranked-item auction

In [Border's theorem for ranked items](border-s-theorem-and-bic-dic-equivalence-for-ranked-items.md), let $J(\theta) = \theta - (1 - F(\theta))/f(\theta)$ be the virtual value, suppose $J$ is increasing, and let $\hat\theta \in [0, 1]$ solve $J(\hat\theta) = 0$. The page assumes $J$ bounded. With $\hat s = F(\hat\theta)$, the function $\hat\psi = \psi^\ast \mathbf 1_{[\hat s, 1]}$ maximizes $\int_0^1 J(F^{-1}(s))\psi(s)\, ds$ over $\psi \in \mathrm{MPS}_w(\psi^\ast)$.

## Proof sketch

Let $c(s) = J(F^{-1}(s))$. Then $\hat\psi \in \mathrm{MPS}_w(\psi^\ast)$, since it is non-negative and non-decreasing with tail integrals at most those of $\psi^\ast$. For $\psi \in \mathrm{MPS}_w(\psi^\ast)$, $\int_0^{\hat s} c\psi \le 0$ because $c < 0$ there and $\psi \ge 0$. On $[\hat s, 1]$, where $c$ is non-negative and non-decreasing, writing $c(x) = c(\hat s) + \nu((\hat s, x])$ with the nonnegative Lebesgue–Stieltjes measure $\nu$ of $c$ and applying Fubini–Tonelli gives

$$
\int_{\hat s}^1 c\psi \le \int_{\hat s}^1 c\psi^\ast = \int_0^1 c\hat\psi.
$$

## Depends on

- [Border's theorem and BIC–DIC equivalence for ranked items](border-s-theorem-and-bic-dic-equivalence-for-ranked-items.md)

## Proof depends on

None: the argument is self-contained.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 4.1. The source shows that expected revenue equals $n\int_0^1 J(F^{-1}(s))\psi(s)\, ds$, so by Theorem 3 revenue maximization is this problem, and obtains $\hat\psi$ for an increasing virtual value with $J(\hat\theta) = 0$ through Corollary 2 and the Fan–Lorentz inequality.
