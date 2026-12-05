# Real-analytic models of differentiable manifolds

A real-analytic atlas can describe a manifold even when the changes of coordinates in its original atlas are only once differentiable. The change is in the choice of charts: the old transition functions do not acquire derivatives they did not have.

Let $M$ be a finite-dimensional, Hausdorff, second-countable real manifold without boundary. Write $\omega$ for real-analytic regularity. If $1\le r\le s\le\omega$, where the orders are positive integers, $\infty$ and $\omega$, then:

- A $C^r$ structure on $M$ admits a compatible $C^s$ structure: forgetting the extra regularity gives the original maximal $C^r$ atlas.
- If two $C^s$ manifolds are $C^r$-diffeomorphic, there exists a $C^s$ diffeomorphism between them. The original map need not be that diffeomorphism.

Neither statement requires compactness. The first starts at $r=1$: a topological atlas in arbitrary dimension is not enough.

## Choosing better charts

Whitney's analytic-model theorem gives, for $r$ finite and positive or $r=\infty$, a $C^r$ diffeomorphism $a:M\to A$ onto an embedded real-analytic manifold in Euclidean space. Pull back the analytic charts of $A$ by $a$. The transported charts have analytic transitions because $a$ cancels out of each transition. They are $C^r$-compatible with the old charts because **both** $a$ and $a^{-1}$ are $C^r$. These transported charts cover $M$, so their maximal $C^r$ enlargement is the old atlas. To obtain an intermediate order $s$, enlarge the transported atlas at order $s$ instead. An already analytic manifold needs no change.

The input here is the part of Whitney's theorem about the **image**, not just existence of a smooth embedding. In its proof a differentiably embedded manifold is replaced, within a neighbourhood, by a different analytic submanifold transverse to the chosen fibres; projection back is a diffeomorphism of the original order. Merely projecting a smooth embedding into fewer coordinates would not make its image analytic. The construction does not use analytic partitions of unity.

## Choosing a better map

Start with analytic manifolds $A,B$ and a $C^1$ diffeomorphism $f:A\to B$. This time their analytic structures are **prescribed**. Use Grauert's embedding theorem to realise both as properly embedded *analytic* submanifolds of Euclidean spaces, by maps analytic for those structures. Whitney's approximation theorem for such submanifolds now produces analytic maps into $B$ arbitrarily close to $f$ through order one. Its error bound is a positive continuous function of the source point; a single approximation on one compact set would not suffice.

Here is why that freedom preserves invertibility. Work on corresponding connected components, and choose a complete Riemannian metric on the target. Require the first jets to stay in the open set of invertible derivatives. Require the values to be within distance one of $f(x)$ and close enough to join $f(x)$ to the approximating value $g(x)$ continuously by a short geodesic. Both requirements permit a positive continuous tolerance, by shrinking in charts on a locally finite cover. The bound of one makes $g$ proper: the inverse image of a compact $K$ is closed in the compact set $f^{-1}(\{y:d(y,K)\le 1\})$. Completeness in finite dimension makes this closed neighbourhood compact. Thus $g$ is a proper local diffeomorphism. Its image is open and closed, and it covers the whole target component. The short-geodesic homotopy to $f$ makes the induced map on fundamental groups surjective (up to base-point change). A connected covering with surjective fundamental-group map has one sheet. Consequently $g$ is bijective; its local inverses are analytic by the analytic inverse function theorem and form its global analytic inverse. This argument does not assert that a weak compact-open approximation is a diffeomorphism.

Finally, if $M,N$ have a specified order $s<\omega$, take analytic models $a:M\to A$ and $b:N\to B$ **of order $s$**. For a given $C^r$ diffeomorphism $f$, approximate $bfa^{-1}$ as above by an analytic diffeomorphism $g$. The map back on the original manifolds is

$$
b^{-1}\circ g\circ a:M\longrightarrow N,
$$

and both it and its inverse are $C^s$. For $s=\omega$ simply use the prescribed analytic structures. For a concrete distinction, take a nonidentity smooth diffeomorphism of the line equal to the identity outside a bounded interval, for example the identity plus a nonzero smooth bump with derivative of absolute value less than one. It is not real analytic. Its pullback of the usual analytic atlas is therefore a *different* maximal analytic atlas, although the two induce the same smooth structure and are analytically isomorphic via the transporting map.

In dimensions two and three there is an additional, separate input: a topological manifold admits a smooth structure, unique up to diffeomorphism. Composing that result with the two statements above gives existence and uniqueness up to real-analytic diffeomorphism starting from the **topological** manifold. It does not turn a specified homeomorphism into an analytic function in unchanged charts. Nor does it classify complex structures on a real surface.

## Proof depends on

- [Inverse function theorem](../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*, Théorèmes 2.12–2.13, pp. 21–22](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=21). Both results are stated with references, not proved there.
- Hassler Whitney, [“Differentiable Manifolds,” *Annals of Mathematics* 37 (1936), §8, Theorems 1 and 2(a,d), p. 654](https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf#page=11). Theorem 1 provides the analytic model; [§28, pp. 671–672](https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf#page=28) finishes the construction. For the prescribed analytic structures use Theorem 2 with finite approximation order one; [§6, p. 652](https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf#page=9) defines the varying tolerance, and [Part VI, pp. 673–680](https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf#page=30) proves the approximation theorem. Whitney distinguishes changing the structure from embedding a given analytic structure on pp. 645–646.
- Hans Grauert, [“On Levi's Problem and the Imbedding of Real-Analytic Manifolds,” *Annals of Mathematics* 68 (1958), 460–472, Theorem 3](https://doi.org/10.2307/1970257). The [real-analytic geometry roadmap, R4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RealAnalyticGeometry/README.md#L928-L932) includes the proper embedding of an arbitrary second-countable real-analytic manifold, not just a compact one.
- For the low-dimensional input, Allen Hatcher, [*The Kirby Torus Trick for Surfaces*, Theorems A and B](https://arxiv.org/html/1312.3518v3), and the [geometric topology roadmap §§11.2–11.2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L7788-L7841). In dimension three distinguish the topological-to-PL theorem (Moise; also A. J. S. Hamilton, [Theorem 2, p. 64](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hamiltontri.pdf#page=2)) from the compatible PL-to-smooth structure and its uniqueness (J. Munkres, *Elementary Differential Topology*, §10). These are not proofs of analytic approximation.
