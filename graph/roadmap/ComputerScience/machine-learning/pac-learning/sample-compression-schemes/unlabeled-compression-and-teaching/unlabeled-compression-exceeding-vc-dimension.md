# A class of VC dimension two with no unlabeled compression scheme of size two

There is a finite concept class of VC dimension two that admits no unlabeled sample compression scheme of size two, so unlabeled compression cannot always match the VC dimension.

For a finite domain $X$ and $C \subseteq \{0,1\}^X$, an unlabeled sample compression scheme of size $k$ consists of a compression map sending each sample $S$ labeled by some $c \in C$ to an unlabeled subset of the points of $S$ of size at most $k$, and a reconstruction map from such subsets to $\{0,1\}^X$, such that the reconstruction of the compressed sample agrees with all labels of $S$.

**Theorem (Palvolgyi-Tardos).** There is an explicit finite concept class of VC dimension $2$, built from a cycle of length five, that admits no unlabeled sample compression scheme of size $2$. In particular, the statement "every class of VC dimension $d$ has an unlabeled compression scheme of size $d$" fails already for $d = 2$.

## Expansion

An unlabeled scheme of size $k$ induces an assignment of compression sets to concepts that must be non-clashing: no two concepts may agree on the union of their assigned sets. The proof exhibits the five-cycle based class and verifies by a combinatorial case analysis that every assignment of sets of size at most $2$ produces a clash. A good expansion adds pages for non-clashing representation maps and the explicit class.

## Depends on

- [Optimal unlabeled compression schemes for maximum classes](unlabeled-compression-for-maximum-classes.md)

## Proof depends on

- [Optimal unlabeled compression schemes for maximum classes](unlabeled-compression-for-maximum-classes.md)

## Sources

- Domotor Palvolgyi, Gabor Tardos, *Unlabeled compression schemes exceeding the VC-dimension*, Discrete Applied Mathematics 276 (2020), main theorem (the VC dimension two counterexample), Sections 2-3. <https://doi.org/10.1016/j.dam.2019.09.022>
