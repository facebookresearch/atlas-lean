# The field of points constructible from prescribed initial data

Identify the Euclidean plane $\mathbb{R}^2$ with $\mathbb{C}$ using its standard origin $0$ and unit point $1$. Let $S \subseteq \mathbb{C}$ be an arbitrary, possibly infinite, set of prescribed points, and mark $0$ and $1$ as well as the points of $S$. The [straightedge-and-compass closure](arbitrary-set-straightedge-and-compass-closure.md) $C(S \cup \{0, 1\})$, which is [the set of points obtainable by finitely many straightedge-and-compass steps](closure-of-an-arbitrary-set-from-finite-subsets.md) from $S \cup \{0, 1\}$, is the smallest [constructible field](complex-subfields-closed-for-construction.md) containing $S$, that is, the smallest subfield of $\mathbb{C}$ containing $S$ and closed under complex conjugation and complex square roots. The prescribed set $S$ need not itself be a field.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Complex subfields closed for straightedge-and-compass construction](complex-subfields-closed-for-construction.md)
- [Straightedge-and-compass closure of an arbitrary set of plane points](arbitrary-set-straightedge-and-compass-closure.md)
- [The closure of an arbitrary set of plane points as a union over finite subsets](closure-of-an-arbitrary-set-from-finite-subsets.md)

## Proof depends on

- [Straightedge-and-compass closed point sets containing zero and one are constructible fields](closed-point-sets-are-constructible-fields.md)
- [The closure of an arbitrary set of plane points as a union over finite subsets](closure-of-an-arbitrary-set-from-finite-subsets.md)

## Expansion

A good expansion compares the statement with Theorem 1 of the source and its Corollary, or with a source that lists the marking rules, and adds the Lean proof from the pages listed above.

## Sources

- Joseph Lipman, *Notes and Exercises on Constructibility*, Purdue MA 553, Fall 2009, PDF dated 9 November 2009, <https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf>, p. 1, Theorem 1 and its Corollary, for the least constructible collection containing a set of complex points. The notes refer to construction axioms given in class and do not list them; the marking rules used here are those of [the page on closed sets](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md).

The main result, for these marking rules, is derived here.
