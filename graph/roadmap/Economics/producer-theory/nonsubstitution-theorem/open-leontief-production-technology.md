# Open Leontief Production Technology

An open Leontief technology has $n$ produced goods and one primary factor, labor. Each good can be produced by finitely many alternative activities, each with constant returns to scale and no joint production.

## Definitions

- An **activity** for good $j \in \lbrace 1, \dots, n \rbrace$ is a pair $(a, \ell)$ with $a \in \mathbb{R}^n_{+}$ and $\ell > 0$. Operating it at level $z \ge 0$ produces $z$ units of good $j$ and nothing else, using $z a$ units of produced goods and $z \ell$ units of labor; this is the constant-returns structure of [constant returns to scale](../constant-returns-to-scale-and-zero-profit/has-constant-returns.md).
- An **open Leontief technology** is a family $(\mathcal{A}_1, \dots, \mathcal{A}_n)$ of nonempty finite sets, where $\mathcal{A}_j$ is the set of activities available for good $j$.
- A **technique** selects one activity $(a^j, \ell_j) \in \mathcal{A}_j$ for each good $j$. It is summarized by the $n \times n$ input matrix $A$ whose $j$-th column is $a^j$ and the labor row vector $\ell = (\ell_1, \dots, \ell_n)$.
- A nonnegative square matrix $A$ is **productive** if there is $x \in \mathbb{R}^n_{+}$ such that every coordinate of $x - A x$ is positive. The technology is **productive** if some technique has a productive input matrix.
- A **production plan** assigns a level $z_{j,(a,\ell)} \ge 0$ to every good $j$ and activity $(a, \ell) \in \mathcal{A}_j$. Its gross output of good $j$, its use of produced inputs, its net output and its labor input are

    $$x_j = \sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}, \qquad u = \sum_{j} \sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}\, a, \qquad x - u, \qquad \sum_{j} \sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}\, \ell.$$

    The plan **produces** a net output $y \in \mathbb{R}^n_{+}$ if $x - u \ge y$.

## Depends on

- [Constant returns to scale](../constant-returns-to-scale-and-zero-profit/has-constant-returns.md)

## Sources

- Paul A. Samuelson, "Abstract of a Theorem Concerning Substitutability in Open Leontief Models", in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951.
- James A. Mirrlees, "The Dynamic Nonsubstitution Theorem", *The Review of Economic Studies* 36(1):67–76, 1969, [doi:10.2307/2296343](https://doi.org/10.2307/2296343).
- Joseph E. Stiglitz, "Non-Substitution Theorems with Durable Capital Goods", *The Review of Economic Studies* 37(4):543–553, 1970, [doi:10.2307/2296484](https://doi.org/10.2307/2296484).
