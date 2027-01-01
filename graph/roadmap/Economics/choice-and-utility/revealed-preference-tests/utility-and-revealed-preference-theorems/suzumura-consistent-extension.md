# Suzumura: consistency is necessary and sufficient for an ordering extension

Suzumura found the exact condition under which a possibly incomplete and intransitive relation can be extended to a complete preorder that keeps all its strict comparisons: no cycle may contain a strict step.

**Setting.** Let $X$ be a nonempty set and $R$ a binary relation on $X$ with asymmetric part $P(R)$: $x\,P(R)\,y$ means $xRy$ and not $yRx$. A complete preorder $\succsim$ is an *ordering extension* of $R$ if $xRy$ implies $x \succsim y$ and $x\,P(R)\,y$ implies $x \succ y$. The relation $R$ is *Suzumura consistent* if for every $k \ge 1$ and $x_0, \dots, x_k \in X$ with $x_{j-1} R x_j$ for $1 \le j \le k$, it is not the case that $x_k\,P(R)\,x_0$.

**Theorem (Suzumura 1976).** The relation $R$ has an ordering extension if and only if it is Suzumura consistent.

**Remarks.** Necessity: a chain from $x_0$ to $x_k$ gives $x_0 \succsim x_k$, contradicting $x_k \succ x_0$. Sufficiency: consistency makes the strict part of $R$ embed in the strict part of the reflexive-transitive closure of $R$, and Szpilrajn's extension theorem (using the axiom of choice for infinite $X$) extends that preorder to a complete one. Every transitive relation is consistent, and so is every relation with no directed $R$-cycle through two or more points. Acyclicity of the strict part alone is not enough: if $xRy$, $yRx$, $yRz$, $zRy$ and $z\,P(R)\,x$, then the only strict step is from $z$ to $x$, but the chain $x, y, z$ violates consistency.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Suzumura, K. (1976). Remarks on the theory of collective choice. Economica 43, 381.](https://doi.org/10.2307/2553273)
