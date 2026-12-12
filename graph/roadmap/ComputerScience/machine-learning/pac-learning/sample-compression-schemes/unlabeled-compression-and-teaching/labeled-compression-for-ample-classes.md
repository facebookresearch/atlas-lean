# Labeled compression schemes of size VC dimension for ample classes

Ample (lopsided, extremal) concept classes of VC dimension $d$ admit proper labeled sample compression schemes of size $d$, extending the Floyd-Warmuth theorem far beyond maximum classes.

Let $X$ be finite and $C \subseteq \{0,1\}^X$. A set $Y \subseteq X$ is shattered by $C$ if $C|_Y = \{0,1\}^Y$, and strongly shattered if some $z \in \{0,1\}^{X \setminus Y}$ has $\{0,1\}^Y \times \{z\} \subseteq C$. $C$ is ample if every shattered set is strongly shattered; equivalently, by the Pajor-Bollobas-Radcliffe sandwich theorem, $|C|$ equals the number of sets shattered by $C$.

**Theorem (Moran-Warmuth).** Every ample class of VC dimension $d$ on a finite domain has a proper labeled sample compression scheme of size $d$: the reconstruction of any compressed sample is a concept of $C$ consistent with the sample.

## Expansion

Ample classes are closed under restriction and under the reduction $C^{x}$ and are characterized by equality in the Pajor sandwich inequality. The scheme compresses a realizable sample by choosing a maximal strongly shattered subset of the sample's support compatible with the labels, and reconstructs by selecting a canonical concept from the corresponding cube of $C$, using the hereditary structure to prove consistency and the size bound. Since every finite maximum class (one meeting the Sauer-Shelah bound with equality) is ample, this also gives labeled schemes of size $d$ for maximum classes. A good expansion adds pages for shattering versus strong shattering, the Pajor sandwich theorem, and closure properties of ample classes.

## Depends on

- [Labelled sample compression scheme](../labelled-sample-compression-scheme.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Proof depends on

- [Sample compression schemes bound the VC dimension](../compression-schemes-bound-vc-dimension.md)
- [Compression schemes for thresholds and intervals](../compression-for-thresholds-and-intervals.md)

## Sources

- Shay Moran, Manfred K. Warmuth, *Labeled compression schemes for extremal classes*, Algorithmic Learning Theory (ALT 2016), LNCS 9925 (2016), main theorem on labeled compression of extremal classes (Section 3). <https://doi.org/10.1007/978-3-319-46379-7_3>
