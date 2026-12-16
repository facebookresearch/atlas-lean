# Schmeidler's existence of pure equilibria in nonatomic games

Schmeidler's theorem shows that a game with a continuum of negligible players and finitely many actions always has an equilibrium in pure strategies: the atomless player space convexifies aggregate behavior, so randomization is unnecessary.

**Setting.** Let $(T,\mathcal{T},\mu)$ be an atomless probability space, $A=\{1,\dots,m\}$ a finite action set with $m\ge1$, and $\Delta(A)\subset\mathbb{R}^m$ the simplex of action distributions. Each player $t\in T$ has a payoff function $u_t:A\times\Delta(A)\to\mathbb{R}$ such that $\nu\mapsto u_t(a,\nu)$ is continuous for every $t$ and $a$, and $t\mapsto u_t(a,\nu)$ is measurable for every $a$ and $\nu$. For a measurable $f:T\to A$ the action distribution is $\mu\circ f^{-1}=\bigl(\mu(f^{-1}(a))\bigr)_{a\in A}$.

**Theorem (Schmeidler 1973).** There exists a measurable $f:T\to A$ such that for $\mu$-almost every $t\in T$

$$
u_t\bigl(f(t),\mu\circ f^{-1}\bigr)=\max_{a\in A}u_t\bigl(a,\mu\circ f^{-1}\bigr).
$$

Atomlessness is essential: with finitely many players pure equilibria can fail to exist, as in matching pennies. Schmeidler first proves existence of an equilibrium in mixed strategies and then purifies it.

## Expansion

- Define the correspondence $\Phi:\Delta(A)\rightrightarrows\Delta(A)$ sending $\nu$ to the set of integrals $\int_T\phi\,d\mu$ of measurable $\phi:T\to\Delta(A)$ with $\phi(t)$ supported on $\arg\max_au_t(a,\nu)$ for almost every $t$.
- Show that $\Phi$ has nonempty convex compact values and a closed graph, using joint measurability of the Carathéodory function $(t,\nu)\mapsto u_t(a,\nu)$, measurable selection, and continuity in $\nu$; Kakutani's theorem gives a fixed point $\nu^\ast$.
- Apply Lyapunov's convexity theorem on the atomless space to replace the mixed selection by a measurable $f$ with $f(t)$ a best reply to $\nu^\ast$ almost everywhere and $\mu\circ f^{-1}=\nu^\ast$.

## Depends on

- [Nonatomic strategic game](nonatomic-strategic-game.md)

## Proof depends on

None.

## Sources

- [Schmeidler, D. (1973). Equilibrium points of nonatomic games. Journal of Statistical Physics 7, 295-300](https://doi.org/10.1007/bf01014905)
