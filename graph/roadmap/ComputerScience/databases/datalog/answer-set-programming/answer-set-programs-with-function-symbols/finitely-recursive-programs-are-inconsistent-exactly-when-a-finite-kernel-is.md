# A disjunctive finitely recursive program has no stable model exactly when it has a finite unstable kernel

A [disjunctive program](disjunctive-program.md) $P$ that is finitely recursive has no [stable model](stable-models-of-disjunctive-programs.md) if and only if it has a finite unstable kernel: a finite downward closed set $K$ of rules of the [ground instantiation](ground-4.md) $\mathrm{Ground}(P)$, containing with each atom occurring in it every rule of $\mathrm{Ground}(P)$ with that atom in its head, that has no stable model.

## Depends on

- [Disjunctive Program](disjunctive-program.md)
- [Ground](ground-4.md)
- [Stable models of disjunctive programs with function symbols](stable-models-of-disjunctive-programs.md)

## Proof depends on

None.

## Expansion

- Define finitely recursive programs, those in which each ground atom depends, through chains of rules of the ground instantiation, on only finitely many ground atoms (Baselice, Bonatti and Criscuolo, Definition 2.1).
- Define the module sequence $P_1 \subseteq P_2 \subseteq \cdots$ of a disjunctive program induced by an enumeration of its ground head atoms (Baselice, Bonatti and Criscuolo, Definition 3.1).
- Prove that every module of a module sequence of a disjunctive program is a downward closed subset of its ground instantiation (stated without proof in Baselice, Bonatti and Criscuolo, Proposition 3.2).
- Prove that the modules of every module sequence of a finitely recursive program are finite (Baselice, Bonatti and Criscuolo, Theorem 3.4).
- Prove that a disjunctive program with an inconsistent module is inconsistent (Baselice, Bonatti and Criscuolo, Proposition 3.8).
- Prove that a disjunctive finitely recursive program all of whose modules are consistent is consistent (Baselice, Bonatti and Criscuolo, Theorem 4.1).
- Prove that a disjunctive program whose ground instantiation has a downward closed subset with no stable model has no stable model (not covered in Baselice, Bonatti and Criscuolo).

## Sources

- S. Baselice, P. A. Bonatti and G. Criscuolo, "On finitely recursive programs", *Theory and Practice of Logic Programming* 9(2):213–238, 2009; read as arXiv:0901.2850v1, <https://arxiv.org/abs/0901.2850v1> (journal reference as above): Definitions 2.1, 3.1 and 4.4, Proposition 3.2, Theorem 3.4, Proposition 3.8, Theorems 4.1 and 4.5 with its proof.
