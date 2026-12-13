# Flat folding a fixed tame crease pattern consistently with boundary decisions is coRE-complete

There is one fixed tame crease pattern on a square of paper such that deciding whether it can be flat-folded consistently with a given finite set of folding decisions at its boundary is coRE-complete, hence undecidable. This holds for labeled and for unlabeled creases.

**Theorem (Eppstein, Theorem 6).** There exists a fixed [tame crease pattern](flat-foldings-of-crease-patterns.md) $P$ on an open square of origami paper, with labeled creases, and also one with unlabeled creases, such that the following problem is undecidable and $\mathsf{coRE}$-complete: given a finite set $F$ of decisions about how to fold creases on the boundary of $P$, can $P$ be flat-folded consistently with $F$?

The crease pattern is fixed, and only the finite set $F$ is the input. In the proof of Theorem 6 (Section 6.7), the decisions in $F$ specify the above–below relation of finitely many folds at the boundary of $P$. The source does not fix further which boundary creases $F$ may name or how $F$ is encoded. Here $\mathsf{coRE}$-complete means that the complement of the problem, the set of $F$ for which $P$ has no flat folding consistent with $F$, is [m-complete](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md) for the recursively enumerable sets, with the finite sets $F$ encoded as natural numbers.

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [m-complete for the recursively enumerable sets](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [The square binary tiling](square-binary-tiling.md)
- [Folding gadgets simulate Boolean circuits in the square binary tiling](folding-gadgets-simulate-circuits-in-binary-tiling.md)
- [Nearby regions determine flat foldability of a tame crease pattern](nearby-regions-determine-flat-foldability.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Proof outline

Fix a universal Turing machine $\mathcal{U}$ that directly simulates other machines on a semi-infinite tape whose finite input is delimited by two active tape terminators. Its halting set is undecidable and RE-complete (Lemma 22 of the source, stated there as standard).

The pattern $P$ consists of scaled copies of one finite crease pattern placed in the rectangles of the square binary tiling, so it has a finite description. Each column of active rectangles of the tiling simulates one time step of $\mathcal{U}$, and each rectangle in it one tape cell. A fixed circuit in each rectangle computes the cell's next state from its neighbors, and also routes the active and passive pattern to the children: an active top rectangle makes its left child active and its right child active and top. The folding gadgets turn this circuit into the crease pattern $P$. The decisions $F$, above–below relations of finitely many folds at the boundary of $P$, fix the input tape of $\mathcal{U}$ and make the root rectangle of the tiling an active top rectangle. A halt gate makes folding fail in the rectangle of the cell and time step at which $\mathcal{U}$ halts.

If $\mathcal{U}$ does not halt, its run determines how to fold every gadget, triggers no halt gate, and gives a flat folding by the nearby-region lemma, since $P$ is tame. Hence $P$ folds consistently with $F$ exactly when $\mathcal{U}$ does not halt on the encoded input. The proof concludes that, because the halting problem for $\mathcal{U}$ on a given input is RE-complete, its complement is coRE-complete, and so is testing whether $P$ can be flat folded consistently with $F$.

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954: Theorem 6 and its proof, Section 6.3 (the plan of the simulation), Section 6.7 ("Universality", with the universal machine $\mathcal{U}$ and Lemma 22), and Lemma 17.
