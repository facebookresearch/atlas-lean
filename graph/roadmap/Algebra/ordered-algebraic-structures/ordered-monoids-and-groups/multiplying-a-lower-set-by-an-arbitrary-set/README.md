# Multiplying a lower set by an arbitrary set

Let $G$ be a commutative group with a preorder for which multiplication by each group element preserves order. A subset $T$ is lower if $x\in T$ and $y\le x$ imply $y\in T$. If $T$ is lower and $S\subseteq G$ is arbitrary, the pointwise product $ST=\{st:s\in S,\ t\in T\}$ is lower. If either $S$ or $T$ is empty, then $ST$ is empty and hence is a lower set.

## Idea

Fix $s\in S$. If $y\le st$ for $t\in T$, multiplying by $s^{-1}$ gives $s^{-1}y\le t$. Lower closure puts $s^{-1}y$ in $T$, so $y$ lies in the same translate $sT$. No closure assumption on $S$ was used.

## Statements

- [Multiplying a lower set by an arbitrary set](statement.md) — `IsLowerSet.mul_left`.
