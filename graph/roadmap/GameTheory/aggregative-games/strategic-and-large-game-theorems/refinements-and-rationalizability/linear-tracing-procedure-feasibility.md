# Feasibility of the Harsanyi-Selten linear tracing procedure

The linear tracing procedure deforms a game in which players best-respond to prior beliefs into the original game; its feasibility theorem guarantees a connected set of equilibria joining the two ends, so tracing always reaches a Nash equilibrium.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. A prior is a mixed profile $p\in\Sigma$. For $t\in[0,1]$ let $G^t$ be the game with the same strategy sets and payoffs

$$
u_i^t(\sigma)=t\,u_i(\sigma)+(1-t)\,u_i(\sigma_i,p_{-i}).
$$

Let $\mathcal{T}_p=\{(t,\sigma)\in[0,1]\times\Sigma:\sigma\in\operatorname{NE}(G^t)\}$ be the graph of the tracing correspondence. At $t=0$ the equilibria of $G^0$ are the profiles of best replies to the prior, and $G^1=G$.

**Theorem (Harsanyi–Selten 1988; Herings 2000).** For every finite game $G$ and every prior $p$, the set $\mathcal{T}_p$ contains a connected component meeting both $\{0\}\times\operatorname{NE}(G^0)$ and $\{1\}\times\operatorname{NE}(G)$. For generic games and priors, $G^0$ has a unique equilibrium, and the component through it is a single path ending at one Nash equilibrium of $G$, the equilibrium selected by the procedure.

## Expansion

- $\mathcal{T}_p$ is compact and the equilibrium correspondence $t\mapsto\operatorname{NE}(G^t)$ is upper hemicontinuous with nonempty values, by Nash's theorem.
- Herings' first proof applies Browder's fixed-point theorem with a parameter to obtain a connected set in $\mathcal{T}_p$ meeting both ends; the second uses a homotopy and the structure of semialgebraic sets.
- For generic data the tracing graph is a piecewise smooth one-dimensional manifold near the unique starting point, so the connected component is a path, giving a unique selected equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Herings, P. J.-J. (2000). Two simple proofs of the feasibility of the linear tracing procedure. Economic Theory 15, 485-490](https://doi.org/10.1007/s001990050024)
- Harsanyi, J. C., and Selten, R. (1988). A General Theory of Equilibrium Selection in Games. MIT Press.
