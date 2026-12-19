# Nishimura–Ok–Quah comprehensive revealed preference theorem

Nishimura, Ok and Quah gave a revealed preference theorem for arbitrary choice environments: data are explained by a complete preorder respecting a given dominance preorder exactly when no revealed cycle contains a strict dominance step.

**Setting.** Let $X$ be a nonempty set with a preorder $\trianglerighteq$ and strict part $\triangleright$. A data set is a family $(A_t, x_t)_{t \in T}$ with $x_t \in A_t \subseteq X$, indexed by any nonempty set $T$. Let $Q$ be the union of $\trianglerighteq$ with the revealed relation $\{(x_t, y) : t \in T,\ y \in A_t\}$. The data are *cyclically consistent relative to* $\trianglerighteq$ if no finite cycle $z_0 Q z_1 Q \dots Q z_k = z_0$ contains a step $z_{j-1} \triangleright z_j$.

**Theorem (Nishimura, Ok and Quah 2017).** There is a complete preorder $\succsim$ on $X$ such that $x \trianglerighteq y$ implies $x \succsim y$, $x \triangleright y$ implies $x \succ y$, and $x_t \succsim y$ for all $t \in T$ and $y \in A_t$, if and only if the data are cyclically consistent relative to $\trianglerighteq$.

**Remarks.** The authors also give topological conditions, for a continuous dominance preorder and finitely many compact feasible sets, under which the rationalizing preorder can be represented by a continuous utility that is strictly increasing for $\triangleright$; with linear budgets in $\mathbb{R}^L_+$ and the coordinatewise order this recovers Afriat's theorem.

## Depends on

None.

## Proof depends on

- [Suzumura: consistency is necessary and sufficient for an ordering extension](suzumura-consistent-extension.md)

## Expansion

- Necessity: a rationalizing preorder contains $Q$ and makes every $\triangleright$ step strict, so a cycle through such a step would give $z \succ z$.
- Sufficiency: let $Q^*$ be the transitive closure of $Q$; consistency gives $x \triangleright y \implies$ not $y Q^* x$, so $\triangleright$ lies in the strict part of $Q^*$.
- Extend $Q^*$ to a complete preorder keeping its strict part by Suzumura's theorem.
- The continuous refinement uses a Levin-type continuous order-extension argument on the topological space.

## Sources

- [Nishimura, H., Ok, E. A. and Quah, J. K.-H. (2017). A comprehensive approach to revealed preference theory. American Economic Review 107, 1239-1263.](https://doi.org/10.1257/aer.20150947)
