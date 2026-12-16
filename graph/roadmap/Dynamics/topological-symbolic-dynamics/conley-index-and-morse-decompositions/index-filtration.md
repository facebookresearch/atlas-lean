# Index filtration of an attractor filtration

For a nonempty isolated invariant set, every index pair can be refined to a lattice of compact sets, one for each attractor of a given attractor filtration, that respects intersections and unions and yields an index pair for every Morse set at once; the empty set, whose only filtration has a single member, is treated separately.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $\mathcal{A}$ be an attractor filtration in $S$, as in [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md); for an attractor $B$ in $S$ let $B^*$ be its dual repeller in $S$ ([Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)). Attractors in $S$, and intersections of an attractor with the dual repeller of another, are isolated invariant sets of $\varphi$, so index pairs for them make sense ([Index pair for an isolated invariant set of a flow](index-pair.md)).

An *index filtration* for $\mathcal{A}$ is a family $\{N(A) : A \in \mathcal{A}\}$ of compact subsets of $\mathbb{R}^n$ such that

1. $N(A \cap B) = N(A) \cap N(B)$ and $N(A \cup B) = N(A) \cup N(B)$ for all $A, B \in \mathcal{A}$; and
2. $(N(A), N(\varnothing))$ is an index pair for $A$, for every $A \in \mathcal{A}$.

**Theorem (Franzosa).**

1. Assume $S \neq \varnothing$, so that $\varnothing$ and $S$ are distinct members of $\mathcal{A}$, and let $(N_1,N_0)$ be an index pair for $S$. Then there is an index filtration $\{N(A) : A \in \mathcal{A}\}$ for $\mathcal{A}$ with $N(S) = N_1$ and $N(\varnothing) = N_0$.
2. For any index filtration and any $A, B \in \mathcal{A}$ with $B \subseteq A$, the pair $(N(A), N(B))$ is an index pair for the Morse set $A \cap B^*$.

When $S = \varnothing$, the only attractor filtration is $\mathcal{A} = \{\varnothing\}$, an index filtration is a single compact set $N(\varnothing)$, and condition 2 asks only that $(N(\varnothing),N(\varnothing))$ be an index pair for $\varnothing$, which holds for every compact set; the two endpoints of an index pair $(N_1,N_0)$ of $\varnothing$ can then be prescribed only when $N_1 = N_0$.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, p. 238) notes that for a totally ordered Morse decomposition this was known earlier, and that the difficulty in the partially ordered case is to satisfy the intersection and the union conditions simultaneously; his model example shows that a natural choice of neighbourhood can violate the union condition.

## Depends on

- [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md)
- [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)
- [Index pair for an isolated invariant set of a flow](index-pair.md)

## Proof depends on

- [Existence of index pairs](existence-of-index-pairs.md)

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §4.1, Remark 4.5, p. 16 (Franzosa's filtration of index pairs indexed by attractor intervals, with the intersection and union properties), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, pp. 235–236 (Morse sets are isolated invariant sets) and p. 238 (definition of an index filtration; existence for any attractor filtration with prescribed $N(S)$ and $N(\varnothing)$, credited to R. Franzosa, Trans. AMS 298 (1986); index pairs for the Morse sets $A \cap B^*$), <https://doi.org/10.1017/S0143385700009445>.
