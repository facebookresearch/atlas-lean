# Relative homology at a single Morse critical point

For a smooth Morse function on a manifold without boundary, crossing a compact band with regular endpoints and just one critical point attaches, up to homotopy, a disk of that point's Morse index. Where its boundary lands determines whether a homology class appears or disappears.

Let $f:M\to\mathbb R$ be a smooth Morse function on a finite-dimensional Hausdorff, second-countable smooth manifold without boundary. Put $A_t=\{x:f(x)\le t\}$. Let $a<b$ be regular values such that $f^{-1}([a,b])$ is compact and has exactly one critical point $p$, of index $k$. This counts **points**, not just distinct critical values: two points at the same height are not a single crossing. Use ordinary singular homology with coefficients in $\mathbb Q$.

## Expansion

- Describe the attaching map to $A_a$. In Morse coordinates about $p$ at height $c$, the height is $c-\|u\|^2+\|v\|^2$ with $k$ negative coordinates. In a small chart the disk $v=0$, $\|u\|^2\le\varepsilon$ meets the level $c-\varepsilon$ in its boundary. The regular band below that level transports its boundary down to $f^{-1}(a)$. This constructs a choice of map $\alpha:\partial D^k\to A_a$; the index alone does not specify it. Replacing $\alpha$ by a homotopic map gives an equivalent attachment relative to $A_a$, not a distinguished parametrisation of the sphere.
- Compare $(A_b,A_a)$ with $(A_a\cup_\alpha D^k,A_a)$ by a homotopy equivalence relative to $A_a$. In the compact band the single-critical-point deformation fixes the lower face while retracting onto that face and the core disk; the intervening regular bands contribute product collars. Extend across $A_a$ by the identity. This is a statement about the pair, not a diffeomorphism with a thickened handle.
- For $k>0$, the characteristic map of the disk induces an isomorphism from $H_j(D^k,\partial D^k)$ to $H_j(A_b,A_a)$: adjoining a boundary collar to $A_a$ gives a neighbourhood retracting onto it, and collapsing $A_a$ leaves the disk modulo its boundary. Thus the relative group is one copy of $\mathbb Q$ in degree $k$ and zero in every other degree. For $k=0$, the boundary is empty and a disjoint point is added, so $H_0(A_b,A_a)=\mathbb Q$ and the higher relative groups vanish, even when $A_a$ is empty.
- For $k>0$ the connecting map sends a generator of $H_k(A_b,A_a)$ to the attaching boundary class in $H_{k-1}(A_a)$, with sign fixed by an orientation of the disk. If this map is zero, inclusion is injective with a one-dimensional cokernel in degree $k$. If it is nonzero, inclusion is surjective in degree $k-1$ with kernel spanned by the boundary class. All inclusion maps outside the affected degree are isomorphisms. For finite-dimensional groups this changes exactly one Betti number by one, up in the former case and down in the latter. An index-zero point only adds a component.
- At an index-one surface saddle, the boundary class is the difference of the two endpoint classes. In the two-minimum disk example, the ends lie in separate lower disks; joining them makes one component out of two without adding a loop. At the first saddle of the vertical torus, the ends lie in the same lower disk; the upper sublevel is an annulus and gains one loop. Components here are those of the **sublevel**, not those of its boundary.

The [Morse inequalities](morse-inequality.md) and [weak inequalities](weak-morse-inequality.md) concern global counts rather than this one inclusion.

## Depends on

- [Morse function](is-morse-function.md)
- [Index in the local quadratic model](morse-quadratic.md)
- [Relative singular homology](../../../Topology/algebraic-topology/singular-homology/relative-homology.md) (integral construction; here the singular chain groups are taken over $\mathbb Q$)

## Proof depends on

- [Morse coordinates near a nondegenerate critical point](morse-lemma.md)
- [Deformation across a regular band](regular-sublevel-bands.md)
- [Homology of a good pair via its quotient](../../../Topology/algebraic-topology/singular-homology/good-pair-quotient-homology.md) (apply the quotient argument with rational coefficients)
- [Exact sequence of a pair](../../../Topology/algebraic-topology/singular-homology/homology-long-exact-sequence-pair.md) (apply the boundary construction to rational chains)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1 Orsay, 2025–26, §6.6, Theorem 6.21, pp. 241–243 (cell and deformation); pp. 212–213 and §7.3, Lemma 7.15, pp. 284, 286–287 (surface saddles).
- Ralph L. Cohen, Kevin Iga and Paul Norbury, [*Topics in Morse Theory: Lecture Notes*](https://math.stanford.edu/~ralph/morsecourse/biglectures.pdf), 9 August 2006, §§5.1–5.2, Theorems 5.1 and 5.6, pp. 33–35 and 38–40. Applied to the compact band with its two boundary levels; the fixed lower face is what permits extension to the sublevels.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Proposition 0.18 (homotopic attaching maps); §2.1, Theorem 2.16, Proposition 2.22 and Example 2.23, pp. 116–118, 124–125; §2.2, pp. 137–138, 153 (cells and coefficients).
- Tau Ceti Project, [Morse theory roadmap, §2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/MorseTheory/README.md#22-deformation-and-adapted-fields), relative cell comparison.
