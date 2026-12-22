
# Rigid wages with diminishing returns ration jobs

In the [static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md), consider the rationing model. Let

$$a^R = \Bigl(\frac{w_0}{\alpha}\Bigr)^{1/(1 - \gamma)}, \qquad N^R(a) = \Bigl(\frac{\alpha}{w_0}\Bigr)^{1/(1 - \alpha)} a^{(1 - \gamma)/(1 - \alpha)}.$$

For every technology $a \in (0, a^R)$:

1. $N^R(a) \in (0, 1)$ is the unique solution of $\alpha N^{\alpha - 1} = w_0 a^{\gamma - 1}$;
2. for each $c > 0$ there is exactly one equilibrium $(\theta(a, c), N(a, c))$ with $\theta(a, c) > 0$, and it has $N(a, c) < N^R(a)$;
3. $N(a, c) \to N^R(a)$ as $c \to 0$.

So jobs are rationed, and rationing unemployment is $1 - N^R(a)$.

## Depends on

- [Static search equilibrium with recruiting costs](static-search-equilibrium-with-recruiting-costs.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the zero of $G$ in item 2.

Otherwise the proof uses only the Beveridge curve and the equilibrium condition of the definition page.

Item 1: $N \mapsto \alpha N^{\alpha - 1}$ is a strictly decreasing bijection of $(0, \infty)$ onto itself, so $\alpha N^{\alpha - 1} = w_0 a^{\gamma - 1}$ has exactly one solution, $N^R(a)$, and it is below $1$ exactly when $a < a^R$. Item 2: along the Beveridge curve, $\theta$ is a continuous, strictly increasing function of $N \in (0, 1)$ with values in $(0, \infty)$, so an equilibrium with positive tightness is a zero in $(0, 1)$ of

$$G(N) = \alpha N^{\alpha - 1} - w_0 a^{\gamma - 1} - \frac{c \kappa}{q(\theta(N))}.$$

$G$ is continuous and strictly decreasing, because $1/q$ is nondecreasing. It tends to $+\infty$ as $N \to 0$, because $1/q(\theta(N))$ stays bounded there, and $G(N^R(a)) = -c \kappa / q(\theta(N^R(a))) < 0$. So $G$ has exactly one zero, and it lies in $(0, N^R(a))$. Item 3: since $\theta(a, c) < \theta(N^R(a))$,

$$0 < \alpha N(a, c)^{\alpha - 1} - w_0 a^{\gamma - 1} \le \frac{c \kappa}{q(\theta(N^R(a)))},$$

and the right side tends to $0$ with $c$, so $\alpha N(a, c)^{\alpha - 1} \to w_0 a^{\gamma - 1}$ and $N(a, c) \to N^R(a)$.

## Sources
- P. Michaillat, "Do matching frictions explain unemployment? Not in bad times", *American Economic Review* 102(4):1721–1750, 2012, <https://doi.org/10.1257/aer.102.4.1721> (version read: the published article on the author's site, <https://pascalmichaillat.org/1.pdf>, with its online appendix, <https://pascalmichaillat.org/1a.pdf>): Section III.A, Proposition 4 with (14) and (15) (pp. 1733–1734), and for item 2 the paragraph after (14) (p. 1734), which says, without a proof, that (3) and (14) determine employment and tightness uniquely and that in equilibrium the wage is below the marginal product of labor. The source's proof of the limit, in Online Appendix A1, is one sentence on continuity; the argument is written out on this page.
