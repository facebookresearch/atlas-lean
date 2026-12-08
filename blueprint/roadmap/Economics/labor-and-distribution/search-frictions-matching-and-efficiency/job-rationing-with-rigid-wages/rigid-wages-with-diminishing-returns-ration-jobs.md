
# Rigid wages with diminishing returns ration jobs

In the [static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md), consider the rationing model. Let

$$a^R = \Bigl(\frac{w_0}{\alpha}\Bigr)^{1/(1 - \gamma)}, \qquad N^R(a) = \Bigl(\frac{\alpha}{w_0}\Bigr)^{1/(1 - \alpha)} a^{(1 - \gamma)/(1 - \alpha)}.$$

For every technology $a \in (0, a^R)$:

1. $N^R(a) \in (0, 1)$ is the unique solution of $\alpha N^{\alpha - 1} = w_0 a^{\gamma - 1}$;
2. if $(\theta(a, c), N(a, c))$ is an equilibrium with $\theta(a, c) > 0$ for each $c > 0$, then $N(a, c) \to N^R(a)$ as $c \to 0$.

So jobs are rationed, and rationing unemployment is $1 - N^R(a)$.

## Depends on

- [Static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md)

## Proof depends on

The proof is a monotonicity argument; it cites no outside theorem.

*Item 1.* $N \mapsto \alpha N^{\alpha - 1}$ decreases strictly and continuously from $\infty$ to $0$ on $(0, \infty)$, so the equation has one root. Solving gives $N^R(a)$, and $N^R(a) < 1$ exactly when $\alpha < w_0 a^{\gamma - 1}$, that is, $a < a^R$.

*Item 2.* Fix $\varepsilon \in (0, N^R(a))$ and let $\theta_\varepsilon$ satisfy $N(\theta_\varepsilon) = N^R(a) - \varepsilon$. Then $\alpha N(\theta_\varepsilon)^{\alpha - 1} - w_0 a^{\gamma - 1} > 0$, and for small $c$ this exceeds $c\kappa/q(\theta_\varepsilon)$, so $g(\theta_\varepsilon) > 0$. Hence $\theta(a, c) > \theta_\varepsilon$ and $N(a, c) > N^R(a) - \varepsilon$.

## Sources
- P. Michaillat, "Do matching frictions explain unemployment? Not in bad times", *American Economic Review* 102(4):1721–1750, 2012, <https://doi.org/10.1257/aer.102.4.1721> (version read: the published article on the author's site, <https://pascalmichaillat.org/1.pdf>, with its online appendix, <https://pascalmichaillat.org/1a.pdf>): Section III.A, Proposition 4 with (14) and (15) (pp. 1733–1734).
