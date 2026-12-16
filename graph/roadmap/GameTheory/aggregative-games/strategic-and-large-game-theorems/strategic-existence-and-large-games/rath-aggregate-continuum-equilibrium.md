# Rath's pure equilibria in continuum games with aggregate interaction

Rath's theorem gives pure-strategy equilibrium existence in continuum games where each payoff depends on the player's own action and on the population's average action, with player-specific compact action sets in Euclidean space.

**Setting.** Let $(T,\mathcal{T},\lambda)$ be an atomless complete probability space and $K\subset\mathbb{R}^n$ a nonempty compact set with convex hull $\operatorname{co}K$. Each player $t$ has a nonempty compact action set $A(t)\subseteq K$, where $t\mapsto A(t)$ has a measurable graph, and a payoff $u_t:K\times\operatorname{co}K\to\mathbb{R}$; each $u_t$ is continuous and $t\mapsto u_t$ is measurable into $C(K\times\operatorname{co}K)$ with the supremum norm. A pure profile is a measurable $f:T\to K$ with $f(t)\in A(t)$ for almost every $t$; its aggregate $\int_Tf\,d\lambda$ lies in $\operatorname{co}K$.

**Theorem (Rath 1992).** There is a pure profile $f$ such that for $\lambda$-almost every $t\in T$

$$
u_t\Bigl(f(t),\int_Tf\,d\lambda\Bigr)=\max_{a\in A(t)}u_t\Bigl(a,\int_Tf\,d\lambda\Bigr).
$$

## Expansion

- For $x\in\operatorname{co}K$ let $B_t(x)=\arg\max_{a\in A(t)}u_t(a,x)$; it has nonempty compact values, closed graph in $x$, and admits measurable selections.
- By Aumann's theorem on the atomless space, $x\mapsto\int_TB_t(x)\,d\lambda$ has nonempty convex compact values in $\operatorname{co}K$, and Fatou's lemma for correspondences gives a closed graph.
- Kakutani's theorem yields $x^\ast\in\int_TB_t(x^\ast)\,d\lambda$; any integrable selection $f$ of $B_t(x^\ast)$ with $\int_Tf\,d\lambda=x^\ast$ is an equilibrium.

## Depends on

- [Nonatomic strategic game](nonatomic-strategic-game.md)

## Proof depends on

None.

## Sources

- [Rath, K. P. (1992). A direct proof of the existence of pure strategy equilibria in games with a continuum of players. Economic Theory 2, 427-433](https://doi.org/10.1007/bf01211424)
