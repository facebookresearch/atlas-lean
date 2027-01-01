# The block steps at the root spell the two concatenations

Let $R$ be the [block-and-unlock system](block-and-unlock-rewrite-system.md) for $n\ge1$ pairs $(\alpha_i,\beta_i)$ of nonempty words over $\{a,b\}$. Let

$$
f(s_1,s_2,s_3,s_4)\to_R^*f(t_1,t_2,t_3,t_4)
$$

by a sequence of rewrite steps in which no step applies the unlock rule at the root. Let $m\ge0$ be the number of the steps that apply a block rule at the root, and let $i_1,\dots,i_m$ be the indices of these rules, in the order of the steps. If $u$ and $v$ are the [outer words](rewriting-keeps-the-outer-word.md) of $t_1$ and $t_3$, then the outer word of $s_1$ is $\alpha_{i_1}\cdots\alpha_{i_m}u$ and that of $s_3$ is $\beta_{i_1}\cdots\beta_{i_m}v$.

In particular, if $s_1=s_3$ and both $t_1$ and $t_3$ are free constants, then $\alpha_{i_1}\cdots\alpha_{i_m}=\beta_{i_1}\cdots\beta_{i_m}$.

## Depends on

- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md)
- [Block-and-unlock steps keep the root symbol and the outer word of a term](rewriting-keeps-the-outer-word.md), for the outer word

## Proof depends on

- [Block-and-unlock steps keep the root symbol and the outer word of a term](rewriting-keeps-the-outer-word.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
