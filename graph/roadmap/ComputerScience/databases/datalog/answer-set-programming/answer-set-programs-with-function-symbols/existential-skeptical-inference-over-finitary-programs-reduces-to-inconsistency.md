# Skeptical inference of existential formulas over finitary programs reduces to inconsistency of finitely recursive programs

Let $P$ be a finitary [normal](is-normal.md) [disjunctive program](disjunctive-program.md) and $\exists F$ a closed existentially quantified formula, and let $(l_{11} \vee l_{12} \vee \cdots) \wedge (l_{21} \vee l_{22} \vee \cdots) \wedge \cdots$ be a conjunctive normal form of $\neg F$. Let $C$ consist of the rules $p_i(\vec x_i) \leftarrow \mathit{not}\, l_{i1}, \mathit{not}\, l_{i2}, \ldots, \mathit{not}\, p_i(\vec x_i)$, one for each clause, with fresh predicate symbols $p_i$ and $\vec x_i$ the variables of the $i$-th clause. Then $P \cup C$ is a normal finitely recursive program, and $\exists F$ holds in every [stable model](stable-models-of-disjunctive-programs.md) of $P$ if and only if $P \cup C$ has no stable model.

## Depends on

- [Is Normal](is-normal.md)
- [Disjunctive Program](disjunctive-program.md)
- [Stable models of disjunctive programs with function symbols](stable-models-of-disjunctive-programs.md)

## Proof depends on

None.

## Expansion

- Define finitely recursive programs, those in which each ground atom depends, through chains of rules of the ground instantiation, on only finitely many ground atoms (Baselice, Bonatti and Criscuolo, Definition 2.1).
- Define finitary programs (Baselice, Bonatti and Criscuolo, Definition 2.2).
- Prove that $P \cup C$ is a normal finitely recursive program (stated without proof in Baselice, Bonatti and Criscuolo, proof of Theorem 5.4).
- Prove that the rules of $C$ add no stable model to $P$ and discard exactly the stable models of $P$ in which some instance of $F$ holds (stated without proof in Baselice, Bonatti and Criscuolo, proof of Theorem 5.4).

## Sources

- S. Baselice, P. A. Bonatti and G. Criscuolo, "On finitely recursive programs", *Theory and Practice of Logic Programming* 9(2):213–238, 2009; read as arXiv:0901.2850v1, <https://arxiv.org/abs/0901.2850v1> (journal reference as above): Definitions 2.1 and 2.2, Theorem 5.4 and its proof.
