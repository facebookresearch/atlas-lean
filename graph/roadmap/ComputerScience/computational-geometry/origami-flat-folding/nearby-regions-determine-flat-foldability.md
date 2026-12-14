# Nearby regions determine flat foldability of a tame crease pattern

Let $P$ be a [tame crease pattern](flat-foldings-of-crease-patterns.md) that has a local flat folding. For a finite set $S$ of creases of $P$, the *nearby region* of $S$ is the set of points of $P$ that can be connected to $S$ by finitely creased curves that intersect only creases in $S$. Then $P$ has a flat folding if and only if the nearby region of every finite set of its creases has a flat folding.

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Proof outline

The "only if" direction is restriction. For the "if" direction, the source's proof enumerates the creases of $P$, which are countable because each has an open neighborhood containing no other crease, as $c_0, c_1, \dots$, and sets $S_i = \{c_j : j \le i\}$. By the hypothesis, the nearby region of each $S_i$ has a flat folding, and the proof notes that "for each $i$, the local region of $S_i$ has a finite set of flat foldings". These flat foldings are the nodes of an infinite tree of finite vertex degree, in which the parent of a node is the restriction of its flat folding to $S_{i-1}$, and König's infinity lemma gives an infinite path in it. Such a path determines above–below relations that satisfy the conditions characterizing flat foldings (Lemma 2), since a violation would already occur in the nearby region of the finitely many creases involved.

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954, Section 6.1 ("Fundamentals"), p. 965: the definition of nearby regions and Lemma 17 with its proof, which uses Lemma 2 (uncrossed layerings) and König's infinity lemma.
