# Termination of a plain π-term

Let $P$ be a plain π-term and let $\to$ denote reduction. The term $P$ *terminates* if there is no sequence $(P_i)_{i\in\mathbb N}$ of plain π-terms with $P_0=P$ and $P_i\to P_{i+1}$ for every $i\ge 0$. The steps are reductions up to structural congruence, not applications of congruence laws alone.

## Depends on

- [Plain π-terms](term.md)
- [Structural congruence](cong.md)
- [Reduction](reduces.md)

## Proof depends on

None.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, Definitions 1 and 2 (pp. 5–7, steps), §2.3, Theorem 1 (p. 11, infinite sequences), and §3, Lemma 1 and its proof (p. 13, termination).
