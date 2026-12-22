# Denjoy distortion and wandering intervals

An irrational circle homeomorphism can have open intervals whose integer iterates are all disjoint. Denjoy's argument compares lengths on the two sides of a single iterate: distortion control prevents both the forward and backward images of a gap from becoming short. The resulting rotation coordinate is a homeomorphism; no differentiability of that coordinate follows here.

## Expansion

- For an orientation-preserving $C^1$ circle diffeomorphism $f$, put $g=\log F'$ for a real lift $F$. This is a well-defined periodic function because $F'>0$ and the lifts differ by integers. Its variation $V$ over one period equals the supremum of $\sum_i |g(x_i)-g(y_i)|$ over finite families of circle arcs with disjoint interiors and endpoints $x_i,y_i$. In particular $V=\int_0^1|g'(s)|\,ds<\infty$ for $C^2$ diffeomorphisms.
- Suppose $V<\infty$ and $J$ is an arc for which $J,fJ,\ldots,f^{n-1}J$ have disjoint interiors, $n\ge1$. For $x,y\in J$ the absolute difference of $\log (f^n)'$ at $x,y$ is at most $V$: the chain rule expresses the difference as a sum of increments on the successive arcs.
- Suppose in addition that $a=\rho(f)$ is irrational. If $I$ were a gap of the exceptional minimal set, there would be infinitely many positive $n$ for which $e^{-V}\le(f^n)'(x)(f^{-n})'(x)\le e^V$ throughout $I$. Take record small distances of $na$ from $0$. On the base, the short arc from $-na$ to $0$ in the shorter direction has its first $n$ translates disjoint in interior. Their endpoint order selects corresponding arcs from $f^{-n}x$ to $x$ upstairs. Apply the distortion bound there and $(f^{-n})'(x)=1/(f^n)'(f^{-n}x)$.
- For those $n$, integration on $I$ gives $|f^n I|+|f^{-n} I|\ge 2e^{-V/2}|I|$ by the arithmetic–geometric mean inequality. The images of a wandering gap have total length at most one, so infinitely many such pairs are impossible. Thus every positive $C^1$ diffeomorphism of irrational rotation number with $\log f'$ of bounded variation is **topologically** conjugate to its rotation; in particular $C^2$ suffices.
- For every irrational $a$ there is a homeomorphism of rotation number $a$ with a wandering interval. Replace the points of one whole $R_a$-orbit in cyclic order by closed arcs of positive summable lengths, rescale the resulting circumference, and carry each inserted arc increasingly and affinely to the next. Collapsing them recovers the rotation; their open interiors wander. This construction by itself gives no derivative estimate.
- For every irrational $a$ and each $0<\eta<1$ there exists a nontransitive orientation-preserving $C^1$ circle diffeomorphism of rotation number $a$ with $\eta$-Hölder derivative. Thus this regularity does not by itself exclude a wandering interval; it is not an example with Lipschitz derivative.

## Depends on

- [Fibres of the irrational rotation coordinate](../circle-homeomorphisms/irrational-rotation-fibres.md)
- [Hölder continuity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md), applied to the derivative with exponent $\eta$.
- [Bounded variation on an ordered set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Variation of a continuously differentiable curve on an interval](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/e-variation-on-icc-eq-of-real-integral-n.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, Theorem 9.4 and remark (1), p. 211 ($C^2$ statement and bounded-variation extension); pp. 215–217 (orbit insertion, Proposition 9.7, Lemma 9.8 and the length argument). Proposition 9.7 states the Hölder existence result and refers elsewhere for its proof; the affine insertion on p. 215 is the topological example.
