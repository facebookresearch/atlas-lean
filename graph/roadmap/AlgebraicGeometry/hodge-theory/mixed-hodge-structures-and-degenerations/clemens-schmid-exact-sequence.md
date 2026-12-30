# Clemens–Schmid exact sequence

Put $\Delta=\{t\in\mathbb C:|t|<1\}$. Let $f:\mathcal X\to\Delta$ be a proper
flat holomorphic map onto $\Delta$, smooth over $\Delta^*=\Delta\setminus\{0\}$.
Assume that $\mathcal X$ is smooth of complex dimension $n+1$, $n\ge 0$,
that $X_0=f^{-1}(0)$ is a reduced simple normal crossings divisor and that
either $f$ is projective or the total space $\mathcal X$ is Kähler.
Use rational singular homology and cohomology, zero in negative degrees.

Let $X_\infty$ be the pullback of $\mathcal X\setminus X_0$ to the universal
cover of $\Delta^*$. On $V^k=H^k(X_\infty)$ take the limiting mixed Hodge
structure for $t$. Write $T_k$ for positive-loop cohomological monodromy,
assumed unipotent, and $N_k=\log T_k$. The weight filtration is the
monodromy filtration centred at $k$. On $H^k(X_0)$ use the mixed Hodge
structure from the alternating complex of the components and their multiple
intersections, and on $H_k(X_0)$ use its dual. The Tate twist $H(a)$ means
$H\otimes\mathbb Q(a)$ with $\mathbb Q(a)$ of type $(-a,-a)$.

**Theorem (Clemens 1977; Morrison 1984; Peters–Steenbrink Theorem 11.43).**
For each parity of the integer $k$ there is a long exact sequence of
rational mixed Hodge structures, with all maps of type $(0,0)$:

$$
\begin{aligned}
\cdots &\longrightarrow H_{2n+2-k}(X_0)(-n-1)
\xrightarrow{\alpha_k} H^k(X_0)
\xrightarrow{\mathrm{sp}_k} V^k \xrightarrow{N_k} V^k(-1) \\
&\xrightarrow{\beta_k} H_{2n-k}(X_0)(-n-1)
\xrightarrow{\alpha_{k+2}} H^{k+2}(X_0)
\xrightarrow{\mathrm{sp}_{k+2}} V^{k+2}\longrightarrow\cdots .
\end{aligned}
$$

To specify the underlying rational maps, fix a sufficiently small closed
tube $M=f^{-1}(\{|t|\le\epsilon\})$ with boundary $E=f^{-1}(\{|t|=\epsilon\})$.
Choose a lift of a base point on the circle to identify $V^k$ with the
cohomology of its fibre. Let $i:X_0\hookrightarrow M$ be the inclusion.
Write $D_j:H^j(M,E)\to H_{2n+2-j}(X_0)$ for cap product with the relative
fundamental class of the complex-oriented tube followed by $(i_*)^{-1}$.

- $\alpha_k$ is $D_k^{-1}$ followed by the map to absolute cohomology and restriction to $X_0$.
- Specialisation $\mathrm{sp}_k$ is $(i^*)^{-1}$ followed by restriction to the chosen smooth fibre.
- $\beta_k=D_{k+2}\circ\delta\circ u^*\circ w_k$, where $w_k:V^k\to H^{k+1}(\mathcal X\setminus X_0)$ is the Wang map, $u:E\hookrightarrow\mathcal X\setminus X_0$ is inclusion and $\delta:H^{k+1}(E)\to H^{k+2}(M,E)$ is the connecting map of the pair.

## Depends on

- [Clemens’s deformation retraction onto the central fibre](clemens-retraction.md)
- [Wang sequence for a semistable degeneration](wang-sequence-for-a-semistable-degeneration.md)
- [Poincaré–Lefschetz duality](../../../Topology/algebraic-topology/orientation-duality/poincare-lefschetz-duality.md)
- [Cohomology long exact sequence of a pair](../../../Topology/algebraic-topology/homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Semistable degeneration and Steenbrink's mixed Hodge complex](semistable-degeneration-and-steenbrink-complex.md)
- [Schmid's limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)
- [Monodromy weight filtration](../variations-of-hodge-structure/monodromy-theorem-and-weight-filtration.md)
- [Cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Deligne's mixed Hodge structure on singular varieties](deligne-mhs-on-singular-varieties.md) for the projective central fibre.
- [Morphisms of mixed Hodge structures](../rational-hodge-structures/mixed-hodge-map.md)

## Proof depends on

- [Local invariant cycle theorem](local-invariant-cycle-theorem.md) for exactness at $V^k$.
- [Poincaré duality](../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md) on the boundary and the smooth fibre.
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md) on the components of the intersections.
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md): exactness of the weight-graded functors.

## Expansion

- Compatibility of $\alpha_k$, $\mathrm{sp}_k$ and $\beta_k$ with the mixed Hodge structures and the indicated Tate twists, including in the nonprojective Kähler case.
- Exactness at $V^k(-1)$.
- Exactness at the homology and cohomology terms of the central fibre.

## Sources

- C. H. Clemens, *Degeneration of Kähler manifolds*, [Duke Math. J. 44 (1977), 215–290](https://doi.org/10.1215/S0012-7094-77-04410-6), §4–§5.
- D. R. Morrison, *The Clemens–Schmid exact sequence and applications*, in *Topics in Transcendental Algebraic Geometry*, [Ann. of Math. Stud. 106, Princeton Univ. Press, 1984, pp. 101–119](https://doi.org/10.1515/9781400881659-009), §1, pp. 108–110.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §11.3, Theorem 11.43.
