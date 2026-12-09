# Distribution functions of super-Fréchet laws

Let $X$ be [super-Fréchet](super-frechet-distribution.md), with distribution function $F$ and $X$ distributed as $f(Y)$ for a Fréchet $Y$ and $f$ as in the definition. Then $0 < F(x) < 1$ for every $x > 0$, and $g_F(x) = 1/(-\log F(x))$ equals $f^{-1}(x)$; in particular $g_F$ is strictly increasing and concave on $(0, \infty)$ with $g_F(x) \to 0$ as $x \downarrow 0$.

## Expansion

Statement prerequisites:

- [Super-Fréchet distribution](super-frechet-distribution.md): the definition.

Proof prerequisites:

The proof is elementary. If $X$ has the law of $f(Y)$ with $Y$ Fréchet and $f$ strictly increasing and convex with $f(0) = 0$, then $f$ is continuous and unbounded on $[0, \infty)$, so $F(x) = \Pr\{Y \le f^{-1}(x)\} = e^{-1/f^{-1}(x)}$ lies in $(0, 1)$ for $x > 0$, and $g_F = f^{-1}$, the inverse of a strictly increasing convex function, is strictly increasing and concave with $g_F(0+) = 0$.

## Sources

- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin*, 2026, <https://doi.org/10.1017/asb.2025.10053>, Section 4, the characterization after Definition 4 (the direction used in the proof of Theorem 2).
