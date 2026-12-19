# Rounding with ties towards the ceiling

In a ring equipped with a linear order and an integer floor and ceiling structure, round(x) is the floor of x when twice the fractional part of x is less than one, and its ceiling otherwise.

## Idea

For example, in $\mathbb{Q}$ the fractional part of $-3/2$ is $1/2$. The tie selects the ceiling, so rounding gives $-1$, not $-2$.

## Statements

- [Rounding with ties towards the ceiling](statement.md) — `round`.
