
# Rationing unemployment is countercyclical and frictional unemployment procyclical

In the rationing model of the [static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md), fix $c > 0$, and for $a \in (0, a^R)$ let $N(a, c)$ be employment in the [unique equilibrium](rigid-wages-with-diminishing-returns-ration-jobs.md). Let $U(a) = 1 - (1 - s) N(a, c)$ be unemployment, $U^R(a) = 1 - N^R(a)$ rationing unemployment and $U^F(a) = U(a) - U^R(a)$ frictional unemployment. Then on $(0, a^R)$, $U$ and $U^R$ are differentiable with negative derivative in $a$, and $U^F$ is differentiable with positive derivative: in a downturn, rationing unemployment rises and frictional unemployment falls.

## Depends on

- [Static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md)
- [Rigid wages with diminishing returns ration jobs](rigid-wages-with-diminishing-returns-ration-jobs.md)

## Proof depends on

- [Rigid wages with diminishing returns ration jobs](rigid-wages-with-diminishing-returns-ration-jobs.md): existence and uniqueness of the equilibrium, and $N(a, c) < N^R(a)$.
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md), for a $C^1$ function of two real variables: differentiability of $N$ in $x$ and the formula for $dN/dx$.

Write $x = w_0 a^{\gamma - 1}$, which is strictly decreasing in $a$ because $\gamma < 1$. Along the Beveridge curve, $\theta$ is a $C^1$ strictly increasing function of $N$, so the equilibrium condition reads

$$\alpha N^{\alpha - 1} - x = R(N), \qquad R(N) = \frac{c \kappa}{q(\theta(N))},$$

with $R$ nondecreasing and $C^1$. The left side minus $R$ has derivative $-\alpha (1 - \alpha) N^{\alpha - 2} - R'(N) < 0$ in $N$. By the implicit function theorem,

$$\frac{dN}{dx} = -\frac{1}{\alpha (1 - \alpha) N^{\alpha - 2} + R'(N)}, \qquad \frac{dN^R}{dx} = -\frac{1}{\alpha (1 - \alpha) (N^R)^{\alpha - 2}}.$$

Both are negative, so $N$ and $N^R$ increase with $a$, and $U$ and $U^R$ decrease. Since $N < N^R$ and $\alpha - 2 < 0$, $N^{\alpha - 2} > (N^R)^{\alpha - 2}$. With $R' \ge 0$, this gives $|dN/dx| < |dN^R/dx|$, so $N^R - N$ increases with $a$. Since $U^F = s N + (N^R - N)$ and $N$ increases with $a$, $U^F$ increases with $a$.

## Sources
- P. Michaillat, "Do matching frictions explain unemployment? Not in bad times", *American Economic Review* 102(4):1721–1750, 2012, <https://doi.org/10.1257/aer.102.4.1721> (version read: the published article on the author's site, <https://pascalmichaillat.org/1.pdf>, with its online appendix, <https://pascalmichaillat.org/1a.pdf>): Section III.B, Proposition 5 (p. 1735), with unemployment (1) (p. 1724) and rationing and frictional unemployment (15) and (16) (p. 1734), and its proof in Online Appendix A1, which ends with the three expressions used here. The proof on this page differentiates the equilibrium condition in $x$; the source's writes the left side of (14) as an integral and differentiates in $a$. The differentiability assumptions on $f$ and $q$ are stated on the definition page.
