# Cattaneo–Ma–Masatlioglu–Suleymanov random attention model

The random attention model maximizes a fixed preference over a randomly drawn consideration set whose distribution responds monotonically to removing unconsidered options; it is characterized by acyclicity of a revealed relation.

**Setting.** $X$ is finite and $\rho(\cdot\mid S)$ is a probability on $S$ for each nonempty $S\subseteq X$. An attention rule gives probabilities $\mu(T\mid S)$ over nonempty $T\subseteq S$; it is monotonic if $\mu(T\mid S)\le\mu(T\mid S\setminus\{b\})$ whenever $b\in S\setminus T$ and $S\setminus\{b\}\ne\emptyset$. Define $aPb$ if $a\ne b$ and $\rho(a\mid S)>\rho(a\mid S\setminus\{b\})$ for some $S\ni a,b$.

**Theorem (Cattaneo, Ma, Masatlioglu and Suleymanov 2020).** There are a strict linear order $\succ$ and a monotonic attention rule $\mu$ with

$$
\rho(a\mid S)=\sum_{T\subseteq S:\ a=\max_\succ T}\mu(T\mid S)
$$

if and only if $P$ is acyclic. Then $a\succ b$ in every representation iff $(a,b)$ lies in the transitive closure of $P$. Deterministic attention filters are the special case of point-mass attention rules.

## Depends on

- [Random choice rule](../../stochastic-choice/stochastic-choice-and-random-utility/random-choice-rule.md)
- [Attention filter](attention-filter.md)
- [Masatlioglu–Nakajima–Ozbay revealed attention](mno-revealed-attention.md)

## Proof depends on

None.

## Expansion

- Necessity: if $b\succ a$, every $T$ with $a$ best excludes $b$, so monotonicity gives $\rho(a\mid S)\le\rho(a\mid S\setminus\{b\})$; hence $aPb$ forces $a\succ b$.
- Sufficiency: fix $\succ$ extending the transitive closure of $P$ and construct a monotonic attention rule by a flow argument over nested menus.
- Identification uses linear extensions as in revealed attention.

## Sources

- [A Random Attention Model](https://doi.org/10.1086/706861) — Cattaneo, M. D., Ma, X., Masatlioglu, Y. and Suleymanov, E. (2020), Journal of Political Economy 128, 2796–2836.
