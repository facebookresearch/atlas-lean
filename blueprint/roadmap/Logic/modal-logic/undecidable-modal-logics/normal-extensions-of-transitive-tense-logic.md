# Normal extensions of transitive tense logic

The tense language has countably many propositional variables $p_0, p_1, \dots$, falsity $\bot$, negation, disjunction and two diamonds, $\Diamond$ (future) and $\blacklozenge$ (past), with the boxes $\Box = \neg\Diamond\neg$ and $\blacksquare = \neg\blacklozenge\neg$. A *tense logic* is a set $L$ of tense formulas that

- contains every formula that is a classical tautology when its variables and its modal subformulas are read as propositional letters, equal subformulas as the same letter;
- contains, for all formulas $p$ and $q$, the K axioms $\Box(p \to q) \to (\Box p \to \Box q)$ and $\blacksquare(p \to q) \to (\blacksquare p \to \blacksquare q)$, the duality axioms $\Diamond p \leftrightarrow \neg\Box\neg p$ and $\blacklozenge p \leftrightarrow \neg\blacksquare\neg p$, and the converse axioms $p \to \Box\blacklozenge p$ and $p \to \blacksquare\Diamond p$;
- is closed under modus ponens, necessitation for both boxes, and uniform substitution of formulas for the variables.

The *normal extensions* of a tense logic $L$ are the tense logics that contain it:

$$\mathrm{NExt}\,L = \{K : K \text{ is a tense logic and } L \subseteq K\}.$$

## Remarks

In the source (Chen and Takahashi, Section 2.1) the boxes $\Box$ and $\blacksquare$ are primitive, with duals $\Diamond = \neg\Box\neg$ and $\blacklozenge = \neg\blacksquare\neg$. A tense logic is a normal bimodal logic, one that contains all classical tautologies and the K axioms and is closed under modus ponens, substitution and necessitation, which contains $p \to \Box\blacklozenge p$ and $p \to \blacksquare\Diamond p$; and $\mathrm{NExt}\,L$ is the lattice of all normal extensions of a tense logic $L$. The source studies $\mathrm{NExt}\,\mathsf{K4}_t$. There $\mathsf{K}_t$ is the least tense logic, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ is the tense logic of transitive Kripke frames $(X, R)$, where $\Box$ quantifies over $R$-successors and $\blacksquare$ over $R$-predecessors.

The source (Section 2.1) also names properties of a tense logic $L$: $L$ is *consistent* if $\bot \notin L$; *Kripke complete* if it is the logic of its Kripke frames; has the *finite model property* if it is the logic of its finite frames; is *tabular* if it is the logic of a single finite frame; is *canonical* if its canonical frame validates it; is *first-order definable* if $L = \mathrm{Log}(\mathcal K)$ for some class $\mathcal K$ of Kripke frames defined by a set of first-order sentences (item (v)), a class that need not be the class of all frames of $L$; is *locally tabular* if each finite set of variables gives finitely many formulas up to equivalence in $L$; and is *decidable* if membership in $L$ is decidable.

A property $P$, identified with the set of logics in $\mathrm{NExt}\,L_0$ having it, is *decidable in $\mathrm{NExt}\,L_0$* if the set $\{\varphi : L_0 \oplus \varphi \in P\}$ is decidable (Definition 2.1, in Section 2.2). Only finitely axiomatizable extensions are considered, since otherwise, by a result of Kuznetsov, only trivial properties would be decidable.

## Expansion

Every finite set of extra axioms can be replaced by the single conjunction, so a finitely axiomatizable extension of $L_0$ has the form $L_0 \oplus \varphi$. If $P$ is undecidable in $\mathrm{NExt}\,(L \oplus \psi)$ for a formula $\psi$, it is undecidable in $\mathrm{NExt}\,L$, because $(L \oplus \psi) \oplus \varphi = L \oplus (\psi \wedge \varphi)$. For unimodal logics, Thomason and Chagrov showed that Kripke completeness, the finite model property and decidability are undecidable in $\mathrm{NExt}\,\mathsf{K}$ and $\mathrm{NExt}\,\mathsf{K4}$, while all of them are decidable in the lattice of extensions of the tense logic of linear frames (Wolter).

## Sources

- Q. Chen and T. Takahashi, "Most properties are undecidable for transitive tense logics", Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, doi:10.4204/EPTCS.447.11; read as arXiv:2606.31863v1, <https://arxiv.org/abs/2606.31863v1>: Section 2 (tense logics, $\mathsf{K4}_t$, the properties, the definition of a decidable property and the reduction between lattices) and the overview table in Section 1.
