# Lifschitz-Pearce-Valverde: strong equivalence is equivalence in here-and-there logic

Two logic programs are strongly equivalent, meaning that they have the same answer sets after adding any third program to both, exactly when they are equivalent in the three-valued intermediate logic of here-and-there.

**Theorem (Lifschitz, Pearce and Valverde, 2001).** Consider propositional logic programs with nested expressions (rules $F \leftarrow G$ with $F, G$ built from atoms, $\top$, $\bot$ by conjunction, disjunction and default negation), read as theories of the logic of here-and-there (HT). An HT-interpretation is a pair $(H, T)$ of sets of atoms with $H \subseteq T$; it forces an atom $p$ iff $p \in H$, forces $F \wedge G$ and $F \vee G$ componentwise, forces $\mathit{not}\ F$ iff $T$ does not classically satisfy $F$, and forces a rule $F \leftarrow G$ iff (i) $T$ classically satisfies $G \to F$ and (ii) if $(H, T)$ forces $G$ then it forces $F$. Programs $P$ and $Q$ are *strongly equivalent* if for every program $R$ with nested expressions the programs $P \cup R$ and $Q \cup R$ have the same answer sets. Then $P$ and $Q$ are strongly equivalent if and only if they have the same HT-models, that is, if and only if they are equivalent in the logic of here-and-there; moreover, in the "only if" direction the distinguishing context $R$ can always be chosen as a set of facts and rules $p \leftarrow q$ between atoms.

## Expansion

Answer sets coincide with the equilibrium models of Pearce: total HT-models $(T, T)$ with no HT-model $(H, T)$, $H \subsetneq T$. If $P$ and $Q$ are HT-equivalent, so are $P \cup R$ and $Q \cup R$, and equilibrium models are defined from HT-models, giving strong equivalence. Conversely, if some $(H, T)$ is an HT-model of $P$ but not of $Q$, the program $R$ consisting of the facts in $H$ and the rules $p \leftarrow q$ for $p, q \in T \setminus H$ (or the facts of $T$ when $T$ is not a model of $Q$) makes $T$ an answer set of exactly one of $P \cup R$, $Q \cup R$.

Key unstated prerequisites needed before this node is ready for formalization:

- The logic of here-and-there and its HT-models.
- Equilibrium models and their coincidence with answer sets of programs with nested expressions.
- The construction of the distinguishing program from a separating HT-model.

## Depends on

- [Answer set of a ground normal program](../ground-is-answer-set.md)

## Proof depends on

- [Answer set of a ground normal program](../ground-is-answer-set.md)
- [Gelfond–Lifschitz reduct of a ground normal program](../ground-reduct.md)

## Sources

- V. Lifschitz, D. Pearce and A. Valverde, "Strongly equivalent logic programs", ACM Transactions on Computational Logic 2(4) (2001), pp. 526–541, [doi:10.1145/383779.383783](https://doi.org/10.1145/383779.383783) (main theorem characterizing strong equivalence by equivalence in the logic of here-and-there).
