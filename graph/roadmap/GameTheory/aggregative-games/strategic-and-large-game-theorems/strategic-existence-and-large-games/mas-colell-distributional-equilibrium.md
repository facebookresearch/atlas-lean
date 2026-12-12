# Mas-Colell's existence of distributional (Cournot-Nash) equilibria

Mas-Colell's theorem gives equilibrium existence for large anonymous games described only by the distribution of payoff characteristics, with a compact metric action space and payoffs continuous in own action and in the action distribution.

**Setting.** Let $A$ be a nonempty compact metric space, $\mathcal{U}_A=C(A\times\mathcal{M}(A))$ with the supremum norm, and $\mu$ a Borel probability measure on $\mathcal{U}_A$. A distributional equilibrium of $\mu$ is a Borel probability measure $\tau$ on $\mathcal{U}_A\times A$ with marginal $\tau_{\mathcal{U}}=\mu$ that is concentrated on $\{(u,a):u(a,\tau_A)=\max_{b\in A}u(b,\tau_A)\}$.

**Theorem (Mas-Colell 1984).** (i) Every large game in distributional form $\mu$ has a distributional equilibrium. (ii) If $A$ is finite and $\mu$ is atomless, there is a symmetric distributional equilibrium: a Borel map $g:\mathcal{U}_A\to A$ such that, with $\tau=\mu\circ(\mathrm{id},g)^{-1}$,

$$
u\bigl(g(u),\tau_A\bigr)=\max_{b\in A}u(b,\tau_A)\quad\text{for }\mu\text{-almost every }u\in\mathcal{U}_A.
$$

## Expansion

- Let $K$ be the set of Borel probability measures on $\mathcal{U}_A\times A$ with $\mathcal{U}_A$-marginal $\mu$; it is convex and weakly compact because $\mu$ is tight on the Polish space $\mathcal{U}_A$ and $A$ is compact.
- Map $\tau\in K$ to the set of $\tau'\in K$ concentrated on best replies to $\tau_A$; values are nonempty by measurable selection of the argmax, convex, and the graph is closed by Berge's maximum theorem and the portmanteau theorem. The Fan–Glicksberg theorem yields a fixed point.
- For (ii), disintegrate the equilibrium over $\mathcal{U}_A$ and purify the conditional action distributions with Lyapunov's theorem on the atomless space $(\mathcal{U}_A,\mu)$, preserving the action marginal.

## Depends on

- [Large game in distributional form](large-game-distributional-form.md)

## Proof depends on

None.

## Sources

- [Mas-Colell, A. (1984). On a theorem of Schmeidler. Journal of Mathematical Economics 13, 201-206](https://doi.org/10.1016/0304-4068(84)90029-6)
