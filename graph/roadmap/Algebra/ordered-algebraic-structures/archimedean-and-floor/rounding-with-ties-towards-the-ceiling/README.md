# Rounding with ties towards the ceiling

Let $R$ be a ring equipped with a linear order and integer floor and ceiling. For $x\in R$, write $r=x-\lfloor x\rfloor$ for its fractional part, casting the floor to $R$. The rounded integer is $\lfloor x\rfloor$ if $2r<1$ and $\lceil x\rceil$ otherwise.

## Idea

For example, in $\mathbb{Q}$ the fractional part of $-3/2$ is $1/2$. The tie selects the ceiling, so rounding gives $-1$, not $-2$.

## Statements

- [Rounding with ties towards the ceiling](statement.md) — `round`.
