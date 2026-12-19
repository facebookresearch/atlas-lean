# The λP context of a register program

Let $P$ have $m$ registers, instructions $1,\ldots,n$ and halt position $n+1$. Its context $\Gamma_P$ in the pure type system λP starts with

$$
N:*,\quad o:N,\quad s:N\to N,\quad P_1:N^m\to *,\ \ldots,\ P_{n+1}:N^m\to *.
$$

Here $N^m\to *$ abbreviates $m$ successive arrows with domain $N$ and final codomain $*$. Write $\bar 0=o$ and $\overline{a+1}=s\,\bar a$ for the numeral of a natural number. For register contents $\vec a$, the type representing the state at position $k$ is $P_k\,\bar{\vec a}$. A vector after a predicate stands for successive applications to its entries, so $P_k\,\bar{\vec a}$ means $P_k\,\bar a_1\cdots\bar a_m$.

Write $\vec x[i:=t]$ for the list $x_1,\ldots,x_m$ with entry $i$ replaced by $t$, and $\Pi\vec x{:}N$ for the product binding all $m$ variables in that order. Extend the context by a fresh variable of each type below, in program order:

- For an increment of register $i$ at $k$, use

    $$
    \Pi\vec x{:}N.\ P_{k+1}\,(\vec x[i:=s\,x_i])\to P_k\,\vec x.
    $$

- For a conditional decrement of register $i$ at $k$ with target $j$, use both types

    $$
    \begin{aligned}
    &\Pi\vec x{:}N.\ P_{k+1}\,(\vec x[i:=o])\to P_k\,(\vec x[i:=o]),\\
    &\Pi\vec x{:}N.\ P_j\,\vec x\to P_k\,(\vec x[i:=s\,x_i]).
    \end{aligned}
    $$

    The first product still binds $x_i$, although neither side of its arrow uses it.

- For halt, use $\Pi\vec x{:}N.\ P_{n+1}\,\vec x$.

## Depends on

- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [The calculus λP](the-calculus-lambda-p.md)
- [Contexts of pure type systems](../../calculus-of-constructions/ctx.md)
- [Pseudo-terms of pure type systems](../../calculus-of-constructions/tm-2.md)
- [The sorts of the λ-cube](../../calculus-of-constructions/cube-sort.md)

## Proof depends on

None.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, pp. 758–759, Definition 2 and the numeral convention before Example 3 (signature, instruction types and context); p. 760, Theorem 4 and its proof (state types).
