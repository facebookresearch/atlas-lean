# Unlabeled compression schemes for maximum classes

Every maximum concept class of VC dimension d, one meeting the Sauer–Shelah bound with equality, has an unlabeled sample compression scheme of size d; a valid general proof uses representation maps rather than corner peelings.

**Theorem (Kuzmin–Warmuth, 2007; Chalopin–Chepoi–Moran–Warmuth, 2022).** Let $X$ be a finite set and $C \subseteq \{0,1\}^X$ a maximum class of VC dimension $d \ge 0$, that is, $|C| = \sum_{i=0}^d \binom{|X|}{i}$. A representation map for $C$ is a bijection $r : C \to \{A \subseteq X : |A| \le d\}$ such that for all distinct $c, c' \in C$ the concepts $c$ and $c'$ disagree on some point of $r(c) \cup r(c')$ (non-clashing). Then $C$ has a representation map. Consequently $C$ has an unlabeled sample compression scheme of size $d$: for every $c \in C$ and every finite $S \subseteq X$, there is exactly one $c' \in C$ with $r(c') \subseteq S$ that agrees with $c$ on $S$, and the scheme compresses the labeled sample $(S, c|_S)$ to the unlabeled set $r(c')$ and reconstructs $c'$ from it.

## Expansion

Given a non-clashing bijection $r$, the compression property follows by counting: for fixed $S$ and labeling $c|_S$, the concepts $c'$ with $r(c') \subseteq S$ restricted to $S$ form, by non-clashing, a family of distinct patterns on $S$; since $C|_S$ is itself maximum of VC dimension $\min(d, |S|)$ and the number of sets $A \subseteq S$ with $|A| \le d$ equals $|C|_S|$, every pattern on $S$ is realized by exactly one such $c'$. The existence of a representation map for every maximum class is proved by Chalopin, Chepoi, Moran and Warmuth by induction on $|X|$ using the reduction $C^x$ and restriction $C - x$ of a maximum class at a point $x$ (both maximum, of VC dimensions $d - 1$ and $d$), together with a structural lemma on how maps for these two classes combine; they also show that the earlier corner-peeling approach does not apply to all maximum classes.

Key unstated prerequisites needed before this node is ready for formalization:

- Maximum classes, their restrictions and reductions at a point, and the Sauer–Shelah bound.
- Representation maps (non-clashing bijections) and the counting argument giving unlabeled compression.
- The inductive construction of representation maps for maximum classes.

## Depends on

- [Labelled sample compression scheme](labelled-sample-compression-scheme.md)

## Proof depends on

- [Labelled sample compression scheme](labelled-sample-compression-scheme.md)
- [Sample compression schemes bound the VC dimension](compression-schemes-bound-vc-dimension.md)

## Sources

- D. Kuzmin and M. K. Warmuth, "Unlabeled compression schemes for maximum classes", Journal of Machine Learning Research 8 (2007), [jmlr.org](https://jmlr.org/papers/v8/kuzmin07a.html) (representation maps and the unlabeled compression scheme); J. Chalopin, V. Chepoi, S. Moran and M. K. Warmuth, "Unlabeled sample compression schemes and corner peelings for ample and maximum classes", Journal of Computer and System Sciences 127 (2022), 1–28, [doi:10.1016/j.jcss.2022.01.003](https://doi.org/10.1016/j.jcss.2022.01.003) (valid proof of the existence of representation maps for all maximum classes and limits of corner peeling).
