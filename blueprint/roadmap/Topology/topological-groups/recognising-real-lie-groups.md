# Recognising real Lie groups from their topology

One can ask whether the multiplication on a topological group is smooth **in some atlas**, even when no differentiable structure has been specified. For a Hausdorff, second-countable, locally compact group $G$, the following conditions are equivalent:

1. The given group and topology admit the structure of a finite-dimensional real Lie group.
2. Some neighbourhood of the identity is homeomorphic to an open neighbourhood of $0$ in $\mathbb R^d$ for some finite $d$.
3. Some neighbourhood $U$ of the identity contains no subgroup other than $\{1\}$.

In (3), one neighbourhood must work for **all** subgroups; it is not enough to exclude each nonidentity element with a neighbourhood chosen for that element. When the conditions hold there is a unique compatible maximal smooth Lie atlas and also a unique compatible maximal real-analytic Lie atlas. The analytic atlas induces the smooth structure. Uniqueness is for the fixed topology and group law, not a uniqueness assertion about smoothings of the underlying space alone.

**Why a Lie group passes the subgroup test.** Choose a norm on its Lie algebra and $r>0$ such that the exponential is injective on $B(0,2r)$ and is a chart onto its image there. Suppose a subgroup lies in $\exp B(0,r)$ and contains $\exp X\ne 1$ with $\|X\|<r$. Take the first positive integer $m$ with $m\|X\|\ge r$. Then $mX$ still lies in $B(0,2r)$, while $(\exp X)^m=\exp(mX)$ also has a logarithm of norm less than $r$. This contradicts injectivity. The Euclidean neighbourhood in (2) follows directly from any Lie chart.

**Why the subgroup test produces charts.** The deep input is the locally compact group approximation theorem of Gleason–Yamabe: some open subgroup $H\le G$ admits, inside every identity neighbourhood in $H$, a compact normal subgroup $K\trianglelefteq H$ with $H/K$ a real Lie group in its quotient topology. Apply this to $U\cap H$ from (3). Then $K=\{1\}$, so $H$ itself has Lie charts with its given topology. The theorem does not require $H$ to be normal in $G$.

To pass from $H$ to $G$, note that $H$ is both open and closed, so its identity component is the identity component $G^0$ of $G$. This component is open in $H$ because $H$ is a manifold. Thus $G^0$ is an open **normal** Lie subgroup, and translations give charts on every coset. For representatives $a,b\in G$ and variables $x,y\in G^0$, multiplication in those charts reads

$$
(ax)(by)=ab\,(b^{-1}xb)y.
$$

Conjugation by $b$ on $G^0$ is a continuous group automorphism, hence smooth between Lie groups. The same observation applied to $(ax)^{-1}=a^{-1}(ax^{-1}a^{-1})$ gives smooth inversion. Second countability rules out uncountably many disjoint open cosets. This constructs a Lie group on the original set and topology; a global faithful matrix representation has not been assumed.

The missing implication from (2) to (3) is itself substantial. A locally Euclidean group is locally connected and bounded in topological dimension. For locally compact groups those two properties imply absence of small subgroups (van den Dries–Goldbring, Corollary 7.7). That is a topological recognition theorem, not an application of an exponential chart: using such a chart before constructing the Lie structure would be circular.

Finally, finite-dimensional real Lie groups have a compatible analytic Lie structure. Continuous homomorphisms between such groups are smooth; in analytic exponential coordinates a smooth homomorphism $f$ is given near the identity by its linear differential, since $f(\exp X)=\exp(df_1 X)$. Translation then makes $f$ analytic everywhere. Applying this to the identity in both directions proves compatibility of any two proposed Lie atlases in the respective categories. Existence of the analytic refinement is a Lie-theoretic input, not a general smoothing theorem for topological manifolds.

The local hypotheses have content. In the additive group $\mathbb Q_p$, every neighbourhood of zero contains a nontrivial subgroup $p^n\mathbb Z_p$, so local compactness alone does not suffice. Conversely, the additive group of an infinite-dimensional real Hilbert space has no small subgroups: nonzero integer multiples eventually leave its unit ball. It is not locally compact, and hence cannot have the indicated Lie structure.

## Depends on

- [Topological group](topological-group.md)
- [Lie group](../../Geometry/differential-topology/lie-group.md)

## Proof depends on

- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../RepresentationTheory/lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=160), ENS 2006–07, §5.1, Theorems 5.5–5.8, pp.160–161. The two recognition results are stated with references to Montgomery and Zippin, *Topological Transformation Groups*, pp.184 and 169, 163 respectively; Paulin does not prove those converses. See also §5.6, Corollary 5.22, p.177 for a proof of automatic **smoothness**, and E.119, pp.199, 210 for the forward subgroup test.
- Lou van den Dries and Isaac Goldbring, [*Seminar notes on Hilbert’s 5th problem*](https://homepages.math.uic.edu/~isaac/h5.pdf), September 2007, pp.1–2 (analytic convention, Main Theorem and open-subgroup approximation theorem), §7, Corollary 7.7, p.24 (locally Euclidean implies no small subgroups). Their historical references distinguish the 1952 contributions of Gleason and of Montgomery–Zippin from Yamabe’s subsequent generalisation.
