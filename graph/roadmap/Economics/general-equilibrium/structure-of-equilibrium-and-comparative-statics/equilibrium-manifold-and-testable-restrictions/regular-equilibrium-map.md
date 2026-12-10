# Regular equilibrium map

Consider an exchange economy with $K$ commodities and $N$ individuals. Individual $n$ has endowment $\omega_n \in \mathbb{R}^K_+$, wealth $y_n = p^\top \omega_n$ at prices $p$, and a smooth demand function $x_n(p, y_n)$ that is homogeneous of degree $0$ and satisfies Walras' law $p^\top x_n(p, y_n) = y_n$. A smooth map $Z$ on $\mathbb{R}^K_+ \times \mathbb{R}^{KN}_+$ is an *excess demand function* if there are such individual demand functions with

$$Z(p, \omega) = \sum_{n=1}^N \bigl(x_n(p, p^\top \omega_n) - \omega_n\bigr), \qquad \omega = (\omega_1, \dots, \omega_N).$$

Prices are normalized by $p^\top p = 1$, so that $Z$ is a map from $S^{K-1}_+ \times \mathbb{R}^{KN}_+$ to $\mathbb{R}^K$, where $S^{K-1}_+$ is the intersection of the unit sphere with $\mathbb{R}^K_+$; the *equilibrium manifold* is $\{(p, \omega) : Z(p, \omega) = 0\}$. A demand function is *rationalizable* if it is derived from the maximization of a smooth, strongly quasi-concave utility.

Let $(\bar p, \bar\omega)$ be a point of the equilibrium manifold, $N(\bar p, \bar\omega)$ a neighborhood of it, and $N(\bar\omega)$ the projection of that neighborhood on the endowments. A smooth map $\pi : N(\bar\omega) \to \mathbb{R}^K_+$ with $\pi(\omega)^\top \pi(\omega) = 1$ is a *regular equilibrium map* over $N(\bar\omega)$ if there is a smooth excess demand function $Z$, defined on $N(\bar p, \bar\omega)$, such that for every $\omega \in N(\bar\omega)$, $Z(\pi(\omega), \omega) = 0$ and the derivative $D_p Z(\pi(\omega), \omega)$ has rank $K - 1$.

Section 2.2 of the source discusses when equilibrium prices are locally a function of endowments, and its question is which smooth maps are regular equilibrium maps, of an economy with arbitrary or with rationalizable individual demands; this page states no such result.

## Depends on

None.

## Proof depends on

None.

## Sources

- P.-A. Chiappori, I. Ekeland, F. Kübler and H. M. Polemarchakis, "Testable implications of general equilibrium theory: a differentiable approach", *Journal of Mathematical Economics* 40:105–119, 2004, <https://doi.org/10.1016/j.jmateco.2003.11.002>: Section 2 (the exchange economy, individual and excess demand, the normalization $p^\top p = 1$, the equilibrium manifold and Definition 1).
