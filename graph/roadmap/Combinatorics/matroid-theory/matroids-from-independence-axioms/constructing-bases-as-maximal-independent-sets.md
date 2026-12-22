# Constructing bases as maximal independent sets

Let a matroid independence system have ground set $E$: the empty set is independent, independence is hereditary, and for every nonmaximal independent $I$ and every inclusion-maximal independent $B$, some $x\in B\setminus I$ makes $I\cup\{x\}$ independent. For every $Y\subseteq E$, each independent subset of $Y$ extends to an inclusion-maximal independent subset of $Y$. All independent sets lie in $E$. It determines a matroid with the same ground set and independent sets, and with bases its inclusion-maximal independent sets.

Source: Mathlib, [`IndepMatroid.matroid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Matroid/IndepAxioms.lean#L142 "IndepMatroid.matroid").
