# The cellular chain complex of a CW complex

Let $X^n$ be the skeleta of a CW complex and put $X^{-1}=\varnothing$.
The cellular chain group in degree $n$ is $H_n(X^n,X^{n-1};\mathbb Z)$.
For $n\geq 1$ the differential is the composite

$$
H_n(X^n,X^{n-1};\mathbb Z)\xrightarrow{\partial}
H_{n-1}(X^{n-1};\mathbb Z)\longrightarrow
H_{n-1}(X^{n-1},X^{n-2};\mathbb Z).
$$

Exactness for the skeleta gives $d^2=0$. Choosing an orientation for each
cell identifies each chain group with the free abelian group on its cells.
For constant coefficients in an abelian group $G$, tensor this complex
over $\mathbb Z$ with $G$.

## Reading the coefficients from sphere maps

The connecting map defines the boundary. To read **one matrix entry**, keep just the target cell whose coefficient you want. Orient the cells by choosing generators of their integral relative disk groups. For an oriented $p$-cell $e$ and a $(p-1)$-cell $b$, with $p\geq2$, form the map

$$
S^{p-1}\xrightarrow{\text{attach }e}X^{p-1}\longrightarrow X^{p-1}/X^{p-2}
\cong\bigvee_c S^{p-1}_c\longrightarrow S^{p-1}_b.
$$

The last arrow collapses the other summands. Give the source the boundary orientation of $e$ and the target the orientation from $b$. The degree, the integer multiplier on top reduced homology, is the coefficient $[e:b]$ in $d_pe$. Indeed the disk-pair boundary of the relative generator is the boundary sphere class; naturality pushes it forward by the attaching map, and projection reads its $b$ coordinate. A column has finite support since the attaching sphere has compact image in a CW complex. Reversing either orientation reverses the entry. In degree one the formula is **end minus start**: the two contributions to the same vertex cancel for a loop. The interval's relative generator maps under the connecting homomorphism to the endpoint difference in $\widetilde H_0(S^0)$, not to a generator of the whole $H_0(S^0)\cong\mathbb Z^2$. The ordinary cellular differential out of degree zero is zero.

For a given cellular map $f:X\to Y$ there is a different matrix. In degree $p\geq1$ start with the **$p$-sphere** of a source cell in $X^p/X^{p-1}$, include it into the wedge, apply the map of quotients induced by $f$, and project onto one target $p$-sphere in $Y^p/Y^{p-1}$. Its degree is the corresponding entry of $f_p$; inclusion and projection select a basis vector and its image coordinate in relative homology. This matrix preserves degree, unlike the boundary. In degree zero $f_0$ just sends each vertex to its image vertex. To use sphere language there, adjoin a disjoint basepoint to each zero-skeleton and use reduced $H_0$; the pointed $S^0$ coefficient is $1$ for the image vertex and $0$ for every other vertex. With any constant abelian coefficient group $G$, each integer entry acts on $G$ by multiplication.

### Why real projective cells sometimes add and sometimes cancel

Use one cell in each dimension $0,\ldots,n$ of $\mathbb{RP}^n$. For $2\leq p\leq n$, its attaching map $S^{p-1}\to\mathbb{RP}^{p-1}$ is the antipodal quotient. After collapsing $\mathbb{RP}^{p-2}$, the two open hemispheres each cover the open target cell once. Choose compatible orientations making the first contribution $+1$. The other differs by the antipode on $S^{p-1}$, of degree $(-1)^p$ (it is the product of $p$ coordinate reflections). Thus $d_p=1+(-1)^p$: it is $2$ for even $p$, zero for odd $p$. This also holds at $p=1$ by endpoint cancellation; it is **not** a formula for $d_0$.

Write $G[2]=\{g\in G:2g=0\}$. Taking kernels modulo incoming images gives the following ordinary homology:

- $H_0(\mathbb{RP}^n;G)=G$, and groups above $n$ vanish.
- In positive even degrees through $n$ the answer is $G[2]$. In odd degrees strictly below $n$ it is $G/2G$.
- If $n$ is odd, $H_n=G$: there is no incoming $(n+1)$-cell. Under $\mathbb{RP}^n\hookrightarrow\mathbb{RP}^{n+1}$ the cellular map is the identity on the common oriented cell, but on this top group it induces $G\to G/2G$. The new boundary, not a change of orientation, accounts for the quotient.

In particular, over $\mathbb Z$ the positive even groups vanish; below the top, odd groups are $\mathbb Z/2$, and an odd top gives $\mathbb Z$. Over $\mathbb F_2$ every degree from $0$ through $n$ gives one copy of $\mathbb F_2$. For the weak CW union $\mathbb{RP}^\infty$ the complex continues indefinitely: $H_0=G$, every positive odd group is $G/2G$, and every positive even group is $G[2]$. There is no top-degree exception.

For $\mathbb{CP}^n$ the real cell dimensions are $0,2,\ldots,2n$. Every adjacent differential is zero, so each of those degrees contributes $G$, and the other groups vanish. The weak CW union $\mathbb{CP}^\infty$ contributes $G$ in every nonnegative even degree and zero in odd degrees. In each projective example reduced homology deletes just the ordinary degree-zero summand. These are additive calculations; no cup product is needed.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md): the chosen cell attachments give the successive skeleta.
- [Relative homology](singular-homology/relative-homology.md)
- [The long exact sequence of a pair](singular-homology/homology-long-exact-sequence-pair.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [A good pair and its quotient](singular-homology/good-pair-quotient-homology.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Cellular Homology,” Lemma 2.34(a) and the construction before Theorem 2.35; “Homology with Coefficients”.
- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=154), ENS M1, 2009–10, §6.1, Props. 6.9–6.10, pp.154–157; §6.3, Prop. 6.14, Cor. 6.15 and Th. 6.16, pp.159–161. For the infinite CW unions see §4.3, examples (5)–(7), pp.81–82.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=149), §2.2, Cellular Boundary Formula, pp.140–141; Example 2.42, p.144.
- Tau Ceti, [Algebraic topology of spaces and manifolds](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/AlgebraicTopology/README.md), §4.2 (local degree and incidence) and §4.6 (projective cells and orientation choices).
