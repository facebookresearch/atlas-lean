# Proper equilibrium

Proper equilibrium refines trembling-hand perfection by requiring that costlier mistakes be infinitely less likely than cheaper ones: a worse pure reply is played with vanishing probability relative to a better one.

**Setting.** Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a finite normal-form game with $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, and payoffs $u_i:S\to\mathbb{R}$ on $S=\prod_iS_i$, extended multilinearly to mixed profiles $\sigma\in\prod_i\Delta(S_i)$. A mixed profile is completely mixed if $\sigma_i(s_i)>0$ for every player $i$ and every $s_i\in S_i$.

**Definition (Proper equilibrium; Myerson 1978).** For $\varepsilon\in(0,1)$, a completely mixed profile $\sigma$ is $\varepsilon$-proper if for every player $i$ and all $s_i,s_i'\in S_i$

$$
u_i(s_i,\sigma_{-i})<u_i(s_i',\sigma_{-i})\ \Longrightarrow\ \sigma_i(s_i)\le\varepsilon\,\sigma_i(s_i').
$$

A profile $\sigma^\ast$ is a proper equilibrium of $G$ if there are $\varepsilon_k\in(0,1)$ with $\varepsilon_k\to0$ and $\varepsilon_k$-proper profiles $\sigma^k$ with $\sigma^k\to\sigma^\ast$.

Every proper equilibrium is a Nash equilibrium: if $s_i$ is not a best reply to $\sigma^\ast_{-i}$, then for large $k$ it is strictly worse than a best reply against $\sigma^k_{-i}$, so $\sigma^k_i(s_i)\le\varepsilon_k$ and $\sigma^\ast_i(s_i)=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Myerson, R. B. (1978). Refinements of the Nash equilibrium concept. International Journal of Game Theory 7, 73-80](https://doi.org/10.1007/bf01753236)
