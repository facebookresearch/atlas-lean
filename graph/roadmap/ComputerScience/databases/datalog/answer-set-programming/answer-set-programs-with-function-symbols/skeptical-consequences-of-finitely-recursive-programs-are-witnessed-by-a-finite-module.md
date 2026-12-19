# Skeptical consequences of a disjunctive finitely recursive program are witnessed by a finite module

Let $P$ be a finitely recursive [disjunctive program](disjunctive-program.md) with module sequence $P_1 \subseteq P_2 \subseteq \cdots$. A ground formula $F$ in the language of $P$ holds in every [stable model](stable-models-of-disjunctive-programs.md) of $P$ if and only if, for some $k \ge 1$, the atoms of $F$ occur in $P_k$ and $F$ holds in every stable model of $P_k$.

## Depends on

- [Disjunctive Program](disjunctive-program.md)
- [Stable models of disjunctive programs with function symbols](stable-models-of-disjunctive-programs.md)

## Proof depends on

None.

## Expansion

- Define finitely recursive programs, those in which each ground atom depends, through chains of rules of the ground instantiation, on only finitely many ground atoms (Baselice, Bonatti and Criscuolo, Definition 2.1).
- Define the module sequence $P_1 \subseteq P_2 \subseteq \cdots$ of a disjunctive program induced by an enumeration of its ground head atoms (Baselice, Bonatti and Criscuolo, Definition 3.1).
- Prove that for $i \le j$ every stable model of $P_j$, and every stable model of $P$, extends a stable model of $P_i$ (used without proof in Baselice, Bonatti and Criscuolo, Proposition 3.2 and Theorem 2.6, citing Lifschitz and Turner).
- Prove that if no member of a finite set $S$ of stable models of $P_k$ is contained in a stable model of $P$, then some $P_j$ with $j > k$ has no stable model extending a member of $S$ (Baselice, Bonatti and Criscuolo, proof of Theorem 4.1).

## Sources

- S. Baselice, P. A. Bonatti and G. Criscuolo, "On finitely recursive programs", *Theory and Practice of Logic Programming* 9(2):213–238, 2009; read as arXiv:0901.2850v1, <https://arxiv.org/abs/0901.2850v1> (journal reference as above): Definitions 2.1 and 3.1, Theorem 4.1 and Theorem 5.2 with its proof.
