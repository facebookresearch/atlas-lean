# Block-and-unlock steps keep the root symbol and the outer word of a term

Let $R$ be the [block-and-unlock system](block-and-unlock-rewrite-system.md) for $n\ge1$ pairs of nonempty words over $\{a,b\}$, with the notation $\widetilde w(t)$ of that page. Every term $t$ over its symbols, free constants and variables has exactly one representation $t=\widetilde w(s)$ with a binary word $w$ and a term $s$ that is a variable or has a root symbol other than $a$ and $b$. Call $w$ the **outer word** of $t$. A variable has no root symbol; the root symbol of a free constant is the constant itself.

Let $t\to_Rt'$. Then $t$ is not a variable, as a rule has the symbol $f$ at the root of its left side.

1. The terms $t$ and $t'$ have root symbols, and these are the same.
2. If $t=\widetilde w(s)$ with the outer word $w$, then $s$ is not a variable, $t'=\widetilde w(s')$ for a term $s'$ with $s\to_Rs'$, and $w$ is the outer word of $t'$.

So if $t\to_R^*\kappa$ for a free constant $\kappa$, then $t=\kappa$.

## Depends on

- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md)
- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
