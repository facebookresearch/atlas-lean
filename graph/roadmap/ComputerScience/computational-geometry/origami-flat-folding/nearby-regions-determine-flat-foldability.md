# Nearby regions determine flat foldability of a tame crease pattern

Let $P$ be a [tame crease pattern](flat-foldings-of-crease-patterns.md) that has a local flat folding. For a finite set $S$ of creases of $P$, the *nearby region* of $S$ is the set of points of $P$ that can be connected to $S$ by finitely creased curves that intersect only creases in $S$. Then $P$ has a flat folding if and only if the nearby region of every finite set of its creases has a flat folding.

The "only if" direction is restriction. For the "if" direction, the creases of $P$ are countable, because each has an open neighborhood containing no other crease; enumerate them as $c_0, c_1, \dots$ and let $S_i = \{c_j : j \le i\}$. The flat foldings of the nearby regions of the sets $S_i$, each joined to its restriction to the nearby region of $S_{i-1}$, form an infinite tree of finite degree. König's lemma gives an infinite path in it, and the above–below relations along this path define a layering of $P$. That layering satisfies the conditions characterizing flat foldings, since a violation would already occur in the nearby region of the finitely many creases involved.

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954, Section 6.1 ("Fundamentals"): the definition of nearby regions and Lemma 17 with its proof, which uses Lemma 2 (uncrossed layerings) and König's infinity lemma.
