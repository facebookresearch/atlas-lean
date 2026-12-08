# Lifting one curve to double covers

Above one embedded circle, a double cover has either one circle wrapping twice or two circles wrapping once. Even when the number of lifts is fixed, whether one of them separates can depend on how the sheets join away from the curve.

## Following the sheets

Let $C$ be the image of a smoothly embedded circle in a closed connected oriented surface $S=\Sigma_g$. For an unbranched double cover $p:\widetilde S\to S$, label the two points over a basepoint. Lifting a loop gives a permutation of these labels, hence a character $\phi:\pi_1(S)\to\mathbb Z/2$. The total space is connected exactly when some loop switches labels. Conversely, every nonzero character gives a connected double cover by the covering correspondence for surfaces. Since the target is abelian of exponent two, the character factors through first homology modulo two.

Start over a point of $C$ and follow the circle once. A switch requires another trip to return: the inverse image is **one** circle mapping with degree two. Without a switch there are **two** circles, each mapping with degree one. Orient the lifts so their projections have positive degree. A lift of degree $d$ then has integral class mapping to $d[C]$. If $C$ is nonseparating, the image of the lift’s class is nonzero by the intersection test downstairs. The lift therefore does not separate the component containing it. In particular, in a **connected** double cover its complement is connected.

## Which curve do we cut?

For nonseparating $C$, choose the transverse dual $D$ from the cut construction, with one crossing. This also makes $D$ nonseparating. Cut along **the dual** and take two copies of the connected cut surface, indexed by $i=0,1$. If $f:D_-\to D_+$ matches boundary parameters downstairs, identify $(z,-,i)$ with $(f(z),+,1-i)$ for $z\in D_-$. Both matches run from a minus rim to a plus rim; both reverse induced boundary orientation. Project each copy by the cut map back to $S$. Each glued pair of half-collars projects to a full collar, with two disjoint such collars above the seam. Off the seam there are already two sheets. Thus this construction is a connected unbranched cover of degree two. Here the cut map identifies the two boundary copies with $D$ and maps the interior homeomorphically onto its complement.

Crossing $D$ switches the copy, so the character counts intersections with $D$ modulo two. Cutting $C$ at its one crossing with $D$ produces one arc in the cut base. Its two copies, one in each sheet, join end to end into a single circle upstairs; its class pushes to $2[C]$. Cutting along **$C$ itself** and using the same cross-match is a different cover: the character pairs with $C$, whose self-intersection is zero. There are now two degree-one lifts. Removing both disconnects the two cut copies although neither circle does so alone. For a horizontal slope on $\mathbb R^2/\mathbb Z^2$, the maps $(x,y)\mapsto(2x,y)$ and $(x,y)\mapsto(x,2y)$ realise the one- and two-component cases respectively.

## Two lifts need not behave alike in different covers

Suppose $C$ separates. Write $L$ and $R$ for the closures of its two sides. As $[C]=0$, every character is zero on $C$: there are always two degree-one seams. Over either side the restriction of the cover is connected if its character is nonzero (a loop joins the two labels), and otherwise consists of two separate copies. To see what happens when one seam is removed, make a vertex for each component over a side and an edge for each glued pair of rims. Each vertex represents a connected surface with connected interior, so removing a seam disconnects the total surface exactly when deleting its edge disconnects this graph.

- If the restrictions to $L$ and $R$ are both nonzero, there is one vertex on each side. Two parallel edges join them. Either seam can be removed without disconnecting the cover, but removing both leaves exactly two components.
- If just one restriction is zero, its two copies meet the connected opposite side by one edge each. Both edges are bridges. Either lifted circle separates, and removing both leaves three components.
- If both restrictions vanish, so does the whole character: the two side groups generate by van Kampen with the basepoint on the seam. This is the trivial double, two disjoint copies of $S$, rather than a connected cover. Since $C$ separates each copy, deleting either lift increases the number of components from two to three; deleting both leaves four.

When both sides have positive genus, assign value one to one handle generator on each side and zero to the others. Each prescription kills the boundary word, a product of commutators, so they agree on the seam and define a single character. Equivalently, construct a connected double of each side by cross-gluing along an interior nonseparating handle circle, then match the two boundary lifts on the left to the two on the right over $C$, reversing boundary orientations. This realises the parallel-edge case. With a disc side the same outcome is impossible: the disc has no nonzero character, and both lifts of its boundary bound discs.

Count cells as a check, not an existence argument. Each base cell has two lifts, so the closed oriented total surface of a connected double has genus $2g-1$. A connected double of a side of genus $h$ with one boundary has two boundary components and Euler characteristic $2(1-2h)$, hence genus $2h-1$. For the genus-two waist between two one-holed tori, taking nonzero characters on both gives two genus-one surfaces with two rims apiece, joined along both rims in a genus-three cover. Turning off one side character gives the same total genus and two separating lifts instead. The sphere admits no connected unbranched double: there is no loop to switch sheets. These are chosen two-sheeted covers, not branched covers, universal covers or the full mod-two homology cover (which has sixteen sheets in genus two).

## Expansion

- Read the number and degrees of components over the marked circle from its permutation of the two sheets.
- For a nonseparating circle, cross-glue along a dual to obtain a single nonseparating lift of degree two; compare cross-gluing along the circle itself.
- For a separating circle, determine whether either lifted seam disconnects the cover from the two restricted characters, including the disconnected-cover case.
- Realise two individually nonseparating seams by choosing a handle on each side, and prove the obstruction when one side is a disc.
- Determine the genera of the connected side covers and the total cover; distinguish the two side patterns on a genus-two waist and the exception on the sphere.

## Depends on

- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md)

## Proof depends on

- [First homology and abelianisation](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=289), Orsay M1, 2025–26, E.88(7–8), pp. 288–289, [solution, pp. 294–296](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=294), for the two constructions. E.77, pp. 241 and 250, checks the Euler characteristic by counting cells. Printed and PDF page numbers coincide.
- Allen Hatcher, [*Algebraic Topology*, §1.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Theorem 1.38, p. 67 (PDF 76), and Proposition 1.39, p. 71 (PDF 80), for the covering correspondence and normal covers. The side-by-side test here uses the character of the chosen double cover.
