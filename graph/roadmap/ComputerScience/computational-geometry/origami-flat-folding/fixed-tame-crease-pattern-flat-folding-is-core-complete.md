# Flat folding a fixed tame crease pattern consistently with boundary decisions is coRE-complete

There is one fixed tame crease pattern on a square of paper such that deciding whether it can be flat-folded consistently with a given finite set of folding decisions at its boundary is coRE-complete, hence undecidable. This holds for labeled and for unlabeled creases.

**Theorem (Eppstein, Theorem 6).** There exists a fixed [tame crease pattern](flat-foldings-of-crease-patterns.md) $P$ on an open square of origami paper, with labeled creases, and also one with unlabeled creases, such that the following problem is undecidable and $\mathsf{coRE}$-complete: given a finite set $F$ of decisions about how to fold creases on the boundary of $P$, can $P$ be flat-folded consistently with $F$?

The crease pattern is fixed, and only the finite set $F$ is the input. In the proof of Theorem 6 (Section 6.7, p. 971), the decisions in $F$ specify the above–below relation of finitely many folds at the boundary of $P$. The source does not fix further which boundary creases $F$ may name or how $F$ is encoded. Here $\mathsf{coRE}$-complete means that the complement of the problem, the set of $F$ for which $P$ has no flat folding consistent with $F$, is [m-complete](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md) for the recursively enumerable sets, with the finite sets $F$ encoded as natural numbers.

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

Fix a universal Turing machine $\mathcal{U}$ that directly simulates other machines on a semi-infinite tape whose finite input is delimited by two active tape terminators. Its halting set is undecidable and $\mathsf{RE}$-complete (Lemma 22 of the source, stated there as standard).

The pattern $P$ consists of scaled copies of one finite crease pattern placed in the rectangles of the square binary tiling, so it has a finite description. A fixed circuit in each rectangle chooses between two behaviors, called active and passive, and the active rectangles form columns; the top rectangles are the active rectangles topmost in a column of active rectangles. Each active rectangle signals its left child to become active but not top; an active top rectangle signals its right child to become active and top, the other active rectangles signal their right children to become passive, and passive rectangles signal both children to become passive, so that making the topmost rectangle of the tiling active and top produces the pattern of Fig. 18 of the source (Section 6.3). Each column of active rectangles simulates one time step of $\mathcal{U}$, and each rectangle in it one tape cell, whose next state the circuit computes from signals exchanged with its neighbors. The folding gadgets turn this circuit into the crease pattern $P$. The decisions $F$, above–below relations of finitely many folds at the boundary of $P$, fix the input tape of $\mathcal{U}$ and make the root rectangle of the tiling an active top rectangle. A halt gate makes folding fail in the rectangle of the cell and time step at which $\mathcal{U}$ halts.

If $\mathcal{U}$ does not halt, its run determines how to fold every gadget, triggers no halt gate, and gives a flat folding by the nearby-region lemma, since $P$ is tame. Hence $P$ folds consistently with $F$ exactly when $\mathcal{U}$ does not halt on the encoded input. The proof concludes that, because the halting problem for $\mathcal{U}$ on a given input is $\mathsf{RE}$-complete, its complement is $\mathsf{coRE}$-complete, and so is testing whether $P$ can be flat folded consistently with $F$.

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954: Theorem 6 and its proof, p. 971; Section 6.3 (the plan of the simulation, with active, passive and top rectangles), pp. 966–967, and Fig. 18; Section 6.7 ("Universality", with the universal machine $\mathcal{U}$ and Lemma 22), pp. 970–971; and Lemma 17, p. 965.
