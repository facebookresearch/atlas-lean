# Right Følner sequences

Let $G$ be a countable group. A **right Følner sequence** is a sequence $(F_n)_{n\in\mathbb N}$ of finite nonempty subsets of $G$ such that, for every $g\in G$,

$$
\lim_{n\to\infty}\frac{|F_ng\mathbin{\triangle}F_n|}{|F_n|}=0,
\qquad F_ng=\{fg:f\in F_n\}.
$$

The sets need not be nested or exhaust $G$. Each cellular-automaton memory window $gS$ is a left translate of $S$, while its thickening $F_nS=\bigcup_{s\in S}F_ns$ is controlled by the right Følner condition. Left and right translation must not be interchanged in a noncommutative group.

## Depends on

- [Amenable groups and the left Følner condition](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md)

## Proof depends on

None; this page defines the sequence condition.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Definition 5.1 and equations (5.1)–(5.3). The symmetric-difference formulation equals twice the one-sided difference formulation because $|F_ng|=|F_n|$.
