
# Flexible wages give full employment without frictions

In the [static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md), consider the MP model and the SZ model with $\alpha \in (0, 1)$. In each of these models, let $(\theta(c), N(c))$ be an equilibrium with $\theta(c) > 0$ for each small $c > 0$. Then, as $c \to 0$, $\theta(c) \to \infty$ and $N(c) \to 1$, so jobs are not rationed.

## Depends on

- [Static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md)

## Proof depends on

The proof is a monotonicity argument; it cites no outside theorem.

Let $\rho(\theta) = \kappa/q(\theta) + \delta (1 - s) \beta \theta$, which is continuous and strictly increasing, with $\rho(\theta) \to \infty$ as $\theta \to \infty$ and a finite limit $\rho_0 \ge 0$ as $\theta \to 0$.

*MP.* An equilibrium tightness satisfies $c \rho(\theta(c)) = 1 - \beta$, so $\rho(\theta(c)) = (1 - \beta)/c \to \infty$, which forces $\theta(c) \to \infty$.

*SZ.* Substitute the Beveridge curve. The left side

$$L(\theta) = \frac{(1 - \beta) \alpha}{1 - \beta (1 - \alpha)} N(\theta)^{\alpha - 1}$$

is continuous and nonincreasing in $\theta$, and it is at least $\ell = \frac{(1 - \beta) \alpha}{1 - \beta (1 - \alpha)}$ because $N \le 1$. An equilibrium tightness satisfies $L(\theta(c)) = c \rho(\theta(c))$, so $c \rho(\theta(c)) \ge \ell$, and again $\theta(c) \to \infty$.

In both models, $N(c) = N(\theta(c)) \to 1$ because $f(\theta) \to 1$.

## Sources
- P. Michaillat, "Do matching frictions explain unemployment? Not in bad times", *American Economic Review* 102(4):1721–1750, 2012, <https://doi.org/10.1257/aer.102.4.1721> (version read: the published article on the author's site, <https://pascalmichaillat.org/1.pdf>, with its online appendix, <https://pascalmichaillat.org/1a.pdf>): Section II.A, Proposition 1, and Section II.B, Proposition 2 (pp. 1728–1730), with their proofs in Online Appendix A1.
