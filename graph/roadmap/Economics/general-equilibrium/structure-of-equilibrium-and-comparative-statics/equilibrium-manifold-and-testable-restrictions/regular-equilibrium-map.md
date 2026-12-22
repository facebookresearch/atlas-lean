# Regular equilibrium map

Consider an exchange economy with a finite set $\iota$ of $K$ commodities and a finite set $I$ of individuals. A demand function is a map $x(p, y)$ of prices $p \in \mathbb{R}^K$ and wealth $y \in \mathbb{R}$ that, on the set of pairs with $p \in \mathbb{R}^K_+$ nonzero and $y \ge 0$, is smooth ($C^\infty$, with derivatives within that set), homogeneous of degree $0$ ($x(tp, ty) = x(p, y)$ for $t > 0$) and satisfies Walras' law $p^\top x(p, y) = y$. For demand functions $x_n$, $n \in I$, the excess demand at prices $p$ and endowments $\omega = (\omega_n)_{n \in I}$ is $Z(p, \omega) = \sum_{n \in I} \bigl(x_n(p, p^\top \omega_n) - \omega_n\bigr)$. Let $S^{K-1}_+$ be the set of $p \in \mathbb{R}^K_+$ with $p^\top p = 1$; the equilibrium manifold of the $x_n$ is the set of $(p, \omega) \in S^{K-1}_+ \times (\mathbb{R}^K_+)^I$ with $Z(p, \omega) = 0$.

Let $\bar p \in \mathbb{R}^K$ and $\bar\omega \in (\mathbb{R}^K)^I$, let $N$ be a set of pairs of prices and endowments, and let $N(\bar\omega)$ be the set of endowments of the points of $N$. A map $\pi$ from endowments to prices is a regular equilibrium map over $N(\bar\omega)$ if $N$ is a neighborhood of $(\bar p, \bar\omega)$ in $S^{K-1}_+ \times (\mathbb{R}^K_+)^I$ contained in that set, $\pi$ is smooth on $N(\bar\omega)$, and there are demand functions $x_n$, $n \in I$, such that $(\bar p, \bar\omega)$ lies on their equilibrium manifold and, for every $\omega \in N(\bar\omega)$,
- $(\pi(\omega), \omega) \in N$,
- $Z(\pi(\omega), \omega) = 0$, and
- the derivative of $Z(\cdot, \omega)$ at $\pi(\omega)$, taken within the nonzero prices of $\mathbb{R}^K_+$ and restricted to the tangent space $\{v : v^\top \pi(\omega) = 0\}$ of the price sphere, has rank $K - 1$.

The requirement that $\pi$ take values in $S^{K-1}_+$ is part of the condition $(\pi(\omega), \omega) \in N$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P.-A. Chiappori, I. Ekeland, F. Kübler and H. M. Polemarchakis, "Testable implications of general equilibrium theory: a differentiable approach", *Journal of Mathematical Economics* 40:105–119, 2004, <https://doi.org/10.1016/j.jmateco.2003.11.002>: introduced here, for the regular equilibrium maps of Definition 1 (Section 2.2, p. 109), which are stated there with demand and excess demand smooth on the closed orthant of prices, the zero price vector included (Section 2.1, pp. 108–109: demand, excess demand, the normalization $p^\top p = 1$, the tangent space of the price sphere and the equilibrium manifold).
