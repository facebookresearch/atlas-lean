# When does a circuit change sheets?

Let $X\xrightarrow{p}Y\xrightarrow{q}B$ be ordinary covering maps with nonempty fibres. If each fibre of $q$ is finite, the composite $q\circ p$ is a covering. The same conclusion need not hold when it is $p$ that has finite fibres: over the Hawaiian earring there is a fixed infinite-sheeted $q$ and a double cover $p$, both with path-connected total spaces, whose composite is not a covering. Even in this tower every path lifts uniquely once its starting point is specified.

**Why the lower fibre matters.** Fix $b\in B$ and an evenly covered open neighbourhood for $q$. Over $b$ there is one point in each sheet. Around each such point take an open neighbourhood evenly covered by $p$ and shrink it inside its particular $q$-sheet. The images under $q$ of the resulting neighbourhoods all contain $b$. If the lower fibre is finite, their intersection is open. Over this common neighbourhood the upper sheets in every lower sheet exhaust the inverse image and project homeomorphically to the base. If both fibres are finite at every point, the composite fibres are finite too. Neither constant degree nor separation is required.

**A test for an uneven neighbourhood.** In an evenly covered open set, a loop lifts within its starting sheet by applying the inverse homeomorphism. It therefore closes from *every* starting point in that fibre. In addition, a continuous map of spaces over the base must send a closed lift to a closed lift of the same loop. We use these necessary conditions in two different ways.

Let $B$ be the planar union of the circles $C_n$ of radius $1/n$ centred at $(1/n,0)$, for $n\ge1$, meeting at $o=(0,0)$. Every neighbourhood of $o$ contains all sufficiently small circles. For each $n$, choose an oriented coordinate $C_n\cong S^1$ taking $o$ to $1$, and write $r_n:B\to S^1$ for this coordinate on $C_n$ and the constant $1$ on $A_n=\{o\}\cup\bigcup_{m\ne n}C_m$. Both pieces are closed: the only possible limit of points from infinitely many different circles is $o$. The formulas agree there. Write $c_n$ for the based circuit whose coordinate is $e^{2\pi i t}$, $0\le t\le1$.

**A fixed tower.** Unwrap the first circle by pulling back the real exponential along $r_1$:

$$Y=\{(b,t)\in B\times\mathbb R:r_1(b)=e^{2\pi i t}\},\qquad q(b,t)=b.$$

Inverse branches over small circle arcs give local sheets over their $r_1$-preimages. The fibre over $o$ is indexed by $\mathbb Z$. Over $C_1$ there is a line parametrised by $t$, and at each integer $k$ the copy $A_1\times\{k\}$ attaches to it. These pieces are path connected, so $Y$ is path connected. Unwrapping $C_n$ instead would make $c_n$ translate the integer fibre by one and every other individual circuit act trivially.

Define $h:Y\to S^1$ to be $1$ on the line and on the attachments at $k\le0$. On the attachment at $k\ge1$ set $h(b,k)=r_{k+1}(b)$. These formulas paste continuously: the line and the individual attachments are closed in $Y$ and form a locally finite family, since a sufficiently small interval in the real coordinate meets at most one integer. The formulas all take the value $1$ where pieces meet. Now pull back the squaring map along $h$:

$$X=\{(y,z)\in Y\times S^1:z^2=h(y)\},\qquad p(y,z)=y.$$

Local square roots over a circle arc give exactly two sheets. At the attachment indexed by $k\ge1$, the lift of $c_{k+1}$ through $q$ stays in that copy and $h$ takes it once around $S^1$. Its square root starting at $+1$ is $e^{\pi i t}$, ending at $-1$. This also verifies path connectedness of $X$: the lifted circuit joins the two points over a chosen attachment vertex, and lifting a path in $Y$ to that vertex joins any point of $X$ to its fibre.

The tower is now fixed. For *each* open $U\ni o$, choose $k\ge1$ with $C_{k+1}\subset U$. Starting at the mark $(k,+1)$ above $o$, the composite lift of $c_{k+1}$ ends at $(k,-1)$. This rules out $U$ as an evenly covered neighbourhood. It is not a failure of path lifting: lift any path through $q$ and then through $p$. Any other composite lift with that start would project under $p$ to the same $q$-lift and therefore be equal to the first one.

**A varying target: why no ordinary cover is universal.** Here the starting point is not the tower but *any* proposed connected covering $s:W\to B$. Mark $w\in s^{-1}(o)$, choose an evenly covered $U$ at $o$, and only then choose $C_n\subset U$. The lift of $c_n$ from $w$ closes. As a target take the pullback $D_n\to B$ of $z\mapsto z^2$ along $r_n$. This is a double cover by the two local square roots. The circuit $c_n$ interchanges its two points over $o$, so it closes from neither mark. The target is path connected: lifting paths to $o$ joins every point to the marked fibre, and that circuit joins the two marks. A map $W\to D_n$ over $B$ would carry the closed lift from $w$ to a closed lift from its image. Thus there is no such map, with either choice of target mark. In particular no connected ordinary cover maps over $B$ to **every** connected cover with prescribed points above $o$. This argument does not assume that $W$ is simply connected.

The earring itself is locally path connected: small open balls centred at $o$ meet each circle in the whole circle or an arc through $o$; elsewhere use a short arc. But $r_n$ sends $c_n$ to a loop of winding one, so arbitrarily small circuits at $o$ are not null-homotopic even in $B$. This excludes a simply connected ordinary cover: in a single sheet such a small circuit would lift closed, contract upstairs, and project to a contraction below. It is the **varying double target**, not this last argument alone, that rules out the universal mapping property.

## Expansion

The common-neighbourhood criterion is the positive comparison. For the counterexample one needs the two coordinate pullbacks, the locally finite pasting of the sheet-changing function, and the two different orders of choice in the closed-lift test. The argument concerns ordinary covers, not a computation of the entire fundamental group or a classification theorem.

## Depends on

- [Paths in a topological space](../path-homotopy/path-topological-space.md)

## Proof depends on

- [The fundamental group of the circle](../homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)

## Sources

- Frédéric Paulin, *Topologie algébrique élémentaire*, ENS, 2009–10: [Propositions 3.10–11 and Corollary 3.12, pp. 37–38](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=37) prove marked lifting; [Prop. 3.26, pp. 43–44](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=44) proves the pullback assertion. [§3.11 and E.20, pp. 51–52](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=51) give the pointed mapping property and ask about the earring. [E.26–27, pp. 57–58](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=58) pose the coordinate-cover and composition problems; in the suggested counterexample the double cover must be the upper map.
- Frédéric Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26: [solution of E.20, pp. 77–79](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=78), using connected doubles to disprove the mapping property; [solution of E.29(1–2), pp. 84–85](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=85), the finite intersection and the infinite tower of attached doubles. The two pullbacks above give a coordinate version of the construction.
- Allen Hatcher, *Algebraic Topology*, [Example 1.25, p. 49](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=58) works out the coordinate windings; [p. 63](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=72) gives the necessary local condition for a simply connected cover. [§1.3, Exercise 6, p. 79](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=88) pictures the infinite lower cover and asks for the upper double cover.
- Jeremy Brazas, [*Semicoverings: a generalization of covering space theory*](https://doi.org/10.4310/hha.2012.v14.n1.a3), *Homology, Homotopy and Applications* 14 (2012), 33–63, [author version, Example 3.8](https://arxiv.org/pdf/1108.3021#page=5), for the distinction between the composite lifting property and an ordinary covering; not the source of the explicit gluing proof.
- [Tau Ceti, *Universal covers*, standing hypotheses](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#standing-hypotheses-and-basepoint-policy): the classical construction assumes a path-connected, locally path-connected, semilocally simply connected base. The counterexamples here come from Paulin’s exercises.
