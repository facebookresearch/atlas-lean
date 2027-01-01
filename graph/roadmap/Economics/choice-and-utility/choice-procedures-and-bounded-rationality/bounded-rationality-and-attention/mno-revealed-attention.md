# Masatlioglu–Nakajima–Ozbay revealed attention

Choice with limited attention is testable: a choice function arises from maximizing a preference over an attention filter exactly when a simple revealed relation, read off from deleting one alternative, has no cycles.

**Setting.** $X$ is finite and $c$ assigns to each nonempty $S\subseteq X$ an element $c(S)\in S$. Define $xPy$ if $x\ne y$ and there is $T\ni x,y$ with $x=c(T)\ne c(T\setminus\{y\})$.

**Theorem (Masatlioglu, Nakajima and Ozbay 2012).** There exist a strict linear order $\succ$ and an attention filter $\Gamma$ with $c(S)$ the $\succ$-best element of $\Gamma(S)$ for all $S$ if and only if $P$ is acyclic (equivalently, $c$ satisfies their WARP with limited attention). Moreover, if $P$ is acyclic, then for distinct $x,y$ the comparison $x\succ y$ holds in every such representation if and only if $(x,y)$ lies in the transitive closure of $P$.

**Proof sketch.** If $xPy$ via $T$, then $y\in\Gamma(T)$, since otherwise $\Gamma(T\setminus\{y\})=\Gamma(T)$ and the choice would not change; hence $x\succ y$, and $P$ is acyclic. Conversely let $\succ$ extend the transitive closure of $P$ and set $\Gamma(S)=\{c(S)\}\cup\{y\in S: c(S)\succ y\}$. If $x\notin\Gamma(S)$ then $x\succ c(S)$, so not $c(S)Px$, hence $c(S\setminus\{x\})=c(S)$ and $\Gamma(S\setminus\{x\})=\Gamma(S)$. For the last claim, if $x\ne y$ and $(x,y)$ is not in the closure, adding $(y,x)$ keeps it acyclic and a linear extension gives a representation with $y\succ x$.

## Depends on

- [Attention filter](attention-filter.md)

## Proof depends on

None.

## Sources

- [Revealed Attention](https://doi.org/10.1257/aer.102.5.2183) — Masatlioglu, Y., Nakajima, D. and Ozbay, E. Y. (2012), American Economic Review 102, 2183–2205.
