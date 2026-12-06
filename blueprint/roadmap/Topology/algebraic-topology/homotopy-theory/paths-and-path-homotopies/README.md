# Paths and path homotopies

- [Path in a topological space](path-topological-space.md)
- [Reverse of a path](inverse-path.md)

## What stays fixed in a path homotopy?

Let $I=[0,1]$ and let $\alpha,\beta:I\to B$ be paths from $x$ to $y$. Think of $t$ as position along a path and $s$ as time during a deformation. A homotopy **with endpoints fixed** is a jointly continuous square $H:I\times I\to B$ with

$$H(t,0)=\alpha(t),\qquad H(t,1)=\beta(t),\qquad H(0,s)=x,\qquad H(1,s)=y.$$

The first two edges are the paths before and after the deformation. The other two are constant: every intermediate path starts at $x$ and ends at $y$. The resulting path classes are the arrows $x\to y$ of the [fundamental groupoid](../fundamental-groupoid.md). When $y=x$, these are the based loop classes forming $\pi_1(B,x)$.

For a covering $p:E\to B$, choose $e$ over $x$ and lift $\alpha$ from $e$. Lift the square starting with this lifted path along its bottom edge. The left edge of the lifted square stays at $e$: it is a continuous path in the discrete fibre over $x$. Thus the top edge is the unique lift of $\beta$ from $e$. The right edge is likewise constant in the fibre over $y$, so the two lifts end at the same point. Transport from $e$ therefore depends on the path class, not its representative. The [transitivity theorem](../../deck-transformation-groups/exists-monodromy-eq.md) goes further: **if $E$ is path-connected**, join two chosen points upstairs by a path and project it to obtain a class transporting the first point to the second.

See Paulin, *Introduction topologique à la géométrie*, [§§1.1–1.2 (pp. 9, 11–13)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=9) and [§§2.6–2.7 (Props. 2.13–2.14, Cor. 2.15 and Prop. 2.18, pp. 46–48)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=46). Mathlib's [endpoint-equality theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L378-L384) states the representative-independence step.

## Forgetting the base point of a loop

A parametrised circle has a direction of travel even when no point of the target is kept fixed. Let $X$ be path-connected and choose $x\in X$. The map that forgets the base point of a loop induces a bijection of sets

$$\{\text{conjugacy classes in }\pi_1(X,x)\}\;\longrightarrow\;[S^1,X],$$

where the right side uses **free** homotopy of continuous maps. No covering space, local path-connectedness or manifold hypothesis is needed. In general the right side is only a set, not a quotient group. In particular one does not also identify a loop with its reverse, unless its class happens to be conjugate to its inverse.

Write paths in the order travelled. For a circle map $a$ with $a(1)=y$, choose a path $p$ from $x$ to $y$. The based loop $p\,a\,\bar p$ determines a conjugacy class independent of $p$: replacing $p$ by $q$ conjugates by the loop $q\bar p$ at $x$. If $H$ freely deforms $a$ to $b$, let $d(s)=H(1,s)$. Cutting the homotopy cylinder at the marked parameter gives a square. Its bottom-then-right boundary path $a\,d$ and left-then-top boundary path $d\,b$ are homotopic with endpoints fixed (the two boundary routes are so in the square itself). Consequently the class computed using $p$ for $a$ equals that computed using $p\,d$ for $b$. This defines a map back from free classes to conjugacy classes.

Conversely, a loop with a path attached before it and the reversed path after it is freely homotopic to the original loop. At time $s$ traverse only the tail $u\mapsto p(s+(1-s)u)$, traverse $a$, and retrace the same tail. Using three fixed parameter intervals makes this a continuous family; at the end the constant waiting intervals can be removed by reparametrisation. For a closed $p$ this proves that conjugate based loops have the same free class. For a path to an arbitrary $y$ it proves surjectivity. Taking $p$ constant when $y=x$ shows that the two constructions are inverse. The [fundamental groupoid](../fundamental-groupoid.md) records exactly the path and its transport in this argument.

For example, when the target is itself the circle the [winding-number identification](../homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md) makes conjugacy trivial. Thus the free class of a continuous circle self-map is determined by one integer, its degree. In period-one coordinates, take a continuous lift $F:\mathbb R\to\mathbb R$ of $t\mapsto f(e^{2\pi i t})$. The increment $F(t+1)-F(t)$ is integer-valued and continuous, hence constant; it is precisely the winding of the image of the standard generator. For an antipodal-equivariant map $f(-z)=-f(z)$, the half-turn increment $F(t+1/2)-F(t)$ lies in $1/2+\mathbb Z$ and is likewise constant. Two half-turns therefore give odd degree. No monotonicity, differentiability or contour integral is involved.

## Sources

Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=21), ENS 2009–10, §2.2, Proposition 2.3 and Exercise E.5 (pp.18–21), and §2.3, E.13(1),(4),(7) (pp.24–25); Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=47), §1.1, Exercise 6 (p.38). Both sources pose the free-loop classification as an exercise; the argument above supplies the proof.

For a worked proof by homotopy extension, see Hatcher, [§4.A, Proposition 4A.2, p.422](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=431). For a CW source with a vertex as base point and a path-connected target, forgetting the base point identifies free homotopy classes with the orbits of the target fundamental group acting on pointed homotopy classes. For the connected source $S^1$ these are conjugacy classes. The CW hypothesis is on the source, not the target; the argument above gives the circle case directly.
