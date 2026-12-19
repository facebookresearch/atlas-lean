# Optimal unlabeled compression schemes for maximum classes

Every maximum class of VC dimension $d$ on a finite domain admits a representation map and hence an optimal unlabeled sample compression scheme of size $d$, while some maximum classes of VC dimension $3$ have no corner.

Let $X$ be finite and $C \subseteq \{0,1\}^X$ a maximum class of VC dimension $d$, meaning $|C| = \sum_{i=0}^{d}\binom{|X|}{i}$. A representation map is a bijection $r : C \to \{A \subseteq X : |A| \le d\}$ such that no two distinct concepts agree on $r(c) \cup r(c')$ (non-clashing). For an ample class (one shattering exactly the sets it strongly shatters), a corner is a concept belonging to a unique maximal cube of $C$, equivalently a concept $c$ such that $C \setminus \{c\}$ is again ample.

**Theorem (Chalopin-Chepoi-Moran-Warmuth).** (i) Every maximum class of VC dimension $d$ on a finite domain admits a representation map, and therefore an unlabeled sample compression scheme of size $d$ (compress a sample labeled by $C$ to $r(c)$ for the consistent concept $c$ with $r(c)$ inside the sample, and reconstruct the unique concept represented by that set); size $d$ is optimal, since compressing the fully labeled domain injects $C$ into the subsets of size at most the scheme size. (ii) There is a maximum class of VC dimension $3$ without any corner, so the corner-peeling constructions proposed earlier for (i) do not apply in general.

## Expansion

Corners of ample classes correspond to partial shellings of the cross-polytope, and an unextendable partial shelling yields, via Hall's construction, the cornerless maximum class of (ii). For (i), the representation map is built by induction on $|X|$ using the restriction and reduction of the class, which are again maximum, together with the characterization of representation maps through unique sink orientations of the one-inclusion graph. A good expansion adds pages for ample classes and cubes, representation maps, and the unique-sink-orientation characterization.

## Depends on

- [Labelled sample compression scheme](../labelled-sample-compression-scheme.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Proof depends on

- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)
- [Sample compression schemes bound the VC dimension](../compression-schemes-bound-vc-dimension.md)

## Sources

- Jeremie Chalopin, Victor Chepoi, Shay Moran, Manfred K. Warmuth, *Unlabeled sample compression schemes and corner peelings for ample and maximum classes*, Journal of Computer and System Sciences 127 (2022), main theorems on maximum classes and the cornerless example. <https://doi.org/10.1016/j.jcss.2022.01.003>
- Dima Kuzmin, Manfred K. Warmuth, *Unlabeled compression schemes for maximum classes*, Journal of Machine Learning Research 8 (2007), original formulation via representation maps (its general construction is corrected by the source above). [https://www.jmlr.org/papers/v8/kuzmin07a.html](https://www.jmlr.org/papers/v8/kuzmin07a.html)
