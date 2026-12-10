# Program equivalence

Consider a relational model with set of states $W$, in which programs $p$ and $q$ denote binary relations $R_p, R_q \subseteq W \times W$. The proposition $p \bowtie q$ (“$p$ tie $q$”, or “$p$ is equivalent to $q$”) is true at a state $a$ when $p$ is equivalent to $q$ at $a$: its truth set is

$$
\{a \in W \mid (\forall b \in W)\ (a, b) \in R_p \leftrightarrow (a, b) \in R_q\}.
$$

## Depends on

None.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 2, p. 2 (program equivalence in the relational semantics).
