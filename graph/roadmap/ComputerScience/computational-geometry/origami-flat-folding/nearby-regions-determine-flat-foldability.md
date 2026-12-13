# Nearby regions determine flat foldability of a tame crease pattern

Let $P$ be a [tame crease pattern](flat-foldings-of-crease-patterns.md) that has a local flat folding. For a finite set $S$ of creases of $P$, the *nearby region* of $S$ is the set of points of $P$ that can be connected to $S$ by finitely creased curves that intersect only creases in $S$. Then $P$ has a flat folding if and only if the nearby region of every finite set of its creases has a flat folding.

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Proof outline

The "only if" direction is restriction. For the "if" direction, fix a local flat folding of $P$; for tame $P$ it is unique up to rigid motion (Observation 16). The creases of $P$ are countable, because each has an open neighborhood containing no other crease; enumerate them as $c_0, c_1, \dots$ and let $S_i = \{c_j : j \le i\}$. The nodes at level $i$ are the layerings of the restriction of the fixed local flat folding to the nearby region of $S_i$ that make it a flat folding, and each node at level $i$ is joined to its restriction to the nearby region of $S_{i-1}$. There are finitely many nodes at each level, because finitely many creases give finitely many cells, each of finite ply. Kőnig's lemma gives a sequence of compatible nodes, one at each level, and their above–below relations define a layering of $P$. That layering satisfies the conditions characterizing flat foldings (Lemma 2), since a violation would already occur in the nearby region of the finitely many creases involved.

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954, Section 2 (the cells of the arrangement of a local flat folding and their ply, p. 955) and Section 6.1 ("Fundamentals"): Observation 16, the definition of nearby regions and Lemma 17 with its proof, which uses Lemma 2 (uncrossed layerings) and König's infinity lemma.
