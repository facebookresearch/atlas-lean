# Bewley Knightian decision theory

Dropping completeness from the Anscombe–Aumann axioms yields unanimity over a set of priors: one act is preferred to another exactly when it has weakly higher expected utility under every prior in a unique closed convex set.

**Setting.** Let $S$ be a finite state space, $X$ the simple lotteries over a set of prizes, and $\mathcal{F}$ the acts $f:S\to X$ with pointwise mixtures. Let $\succsim$ be a reflexive, transitive relation on $\mathcal{F}$, complete on constant acts, satisfying independence ($f\succsim g\iff\alpha f+(1-\alpha)h\succsim\alpha g+(1-\alpha)h$ for $\alpha\in(0,1]$), monotonicity ($f(s)\succsim g(s)$ for all $s$ implies $f\succsim g$), continuity (for all $f,g,h$ the set $\{\alpha\in[0,1]:\alpha f+(1-\alpha)g\succsim h\}$ and its counterpart for $h\succsim\cdot$ are closed) and nondegeneracy ($f\succ g$ for some acts).

**Theorem (Bewley 2002).** There are a nonconstant affine $u:X\to\mathbb{R}$ and a nonempty closed convex set $C\subseteq\Delta(S)$ such that

$$
f\succsim g\iff\sum_{s\in S}p(s)\,u(f(s))\ge\sum_{s\in S}p(s)\,u(g(s))\quad\text{for all }p\in C.
$$

The set $C$ is unique and $u$ is unique up to positive affine transformation.

## Expansion

- Apply the von Neumann–Morgenstern theorem to constant acts to obtain $u$.
- Show that $K=\{u\circ f-u\circ g:f\succsim g\}\subseteq\mathbb{R}^{S}$ is a closed convex cone containing the nonnegative orthant, using independence, monotonicity and continuity.
- Apply the bipolar theorem: $K$ is the dual of its dual cone, whose normalized elements form a closed convex $C\subseteq\Delta(S)$.
- Deduce uniqueness of $C$ from uniqueness of the dual cone of $K$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Bewley (2002), Knightian decision theory. Part I, Decisions in Economics and Finance](https://doi.org/10.1007/s102030200006)
