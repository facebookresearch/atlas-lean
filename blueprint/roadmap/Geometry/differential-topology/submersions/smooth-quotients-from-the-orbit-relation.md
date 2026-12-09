# When a smooth orbit space is a submersion quotient

For a smooth action of a Lie group $G$ on $X$, it is not necessary that the action be free, or even proper, for the space of orbits to have smooth quotient coordinates. What matters is how the *pairs* of points on the same orbit fit together. Throughout, manifolds are finite-dimensional, real, Hausdorff, second-countable and without boundary. Give $Q=G\backslash X$ the quotient topology and write $q:X\to Q$.

**Criterion.** There is a smooth manifold structure on $Q$ for which $q$ is a submersion if and only if

$$
R=\{(u,v)\in X\times X:v=g\cdot u\text{ for some }g\in G\}
$$

is a **closed embedded** submanifold of $X\times X$. The smooth structure, when it exists, is unique. Closedness concerns separation of the quotient; embeddedness is what permits a transverse coordinate system to distinguish nearby orbits.

For necessity, $R$ is the inverse image of the diagonal of $Q\times Q$ under $q\times q$. The diagonal is closed and embedded, and $q\times q$ is a submersion, so its inverse image is closed and embedded as well.

For sufficiency, the quotient map is open: the saturation of an open set is the union of its translates. Two unrelated representatives have a product neighbourhood disjoint from $R$ by closedness; the two open sets have disjoint images in $Q$. Thus $Q$ is Hausdorff, and the images of a countable base for $X$ give a countable base for $Q$.

Fix $x\in X$. Write $p_1,p_2:R\to X$ for the coordinate projections. At $(x,x)$ both differentials are onto, since the diagonal map is a common section. In $T_xX$ put $V=\{w:(0,w)\in T_{(x,x)}R\}$. Subtracting a diagonal vector gives the useful test

$$
(v,w)\in T_{(x,x)}R\quad\Longleftrightarrow\quad w-v\in V.
$$

Take a small embedded disk $S$ through $x$ with tangent space complementary to $V$. Near $(x,x)$, $P=p_2^{-1}(S)$ is a submanifold because $p_2$ is a submersion there. The test shows that $d(p_1|_P)$ is an isomorphism: for each $v$ the one possible $w\in T_xS$ is the projection of $v$ along $V$. By local inversion, nearby $u$ have a smooth choice $r(u)\in S$ with $(u,r(u))\in R$. On the disk, $r(s)=s$, by uniqueness in the inverse chart. Moreover, shrink $S$ so that *any* related pair in $S\times S$ is in that chart: this is possible precisely because the manifold topology of $R$ is the subspace topology. If $(s,t)$ is such a pair, it has the same first projection as $(s,s)$ and so $s=t$. This last step rules out a distant return of an orbit to the small disk, not merely a second solution within one local parametrisation of the orbit.

The map $r$ is a submersion after shrinking about $x$, since it restricts to the identity on $S$. Using its projection coordinates, choose an open neighbourhood $U$ of $x$ with $r(U)=S_0\subset S\cap U$, where $S_0$ is an open disk. Then $q(U)=q(S_0)$ is open and $q|_{S_0}$ is a homeomorphism onto it: for open $O\subset S_0$ its image is $q(U\cap r^{-1}(O))$, which is open. In these coordinates $q|_U$ is exactly $r$.

For two such charts and representatives $s_1,s_2$ of the same point, choose one $g$ with $g\cdot s_1=s_2$. Near $s_1$ the change of representatives is $s\mapsto r_2(g\cdot s)$, which is smooth; use $g^{-1}$ for its inverse. This gives the claimed atlas and makes $q$ a submersion. Finally a submersion admits smooth local sections. If two smooth structures worked, composing local sections for each with $q$ into the other would make the identity smooth in both directions.

For example, let the orientation-preserving affine group of the line act on the plane by $(a,b)\cdot(u,t)=(au+b,t)$, $a>0$. Its orbit relation is the single regular equation $t=t'$ in the pair of plane coordinates. Its quotient is the $t$-line. The action is effective but a point has a noncompact group of dilations fixing it: neither freeness nor properness accounts for the quotient in this presentation.

There is also a short route through Godement’s quotient theorem, stated by Kubarski. For a smooth embedded equivalence relation it suffices here to check that the first projection is a submersion everywhere, not just on the diagonal. At any $(x,y)\in R$, choose $g$ with $g\cdot x=y$. The graph map $u\mapsto(u,g\cdot u)$ is a smooth section of $p_1$ through $(x,y)$: it is smooth into $R$ because $R$ is embedded. Differentiating the section gives a right inverse to $d p_1$ at that pair. Closedness gives the Hausdorff quotient as above, so the general theorem applies without assumptions on stabilizers.

## Depends on

- [Lie group](../lie-group.md)
- [Quotient topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Surjective differential into a finite-dimensional manifold gives a submersion](of-surjective-mfderiv.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=196), ENS 2006–2007, §5.8, Theorem 5.42 and following remark, p. 196. Paulin attributes sufficiency to J. Dieudonné, *Éléments d’analyse*, vol. 3, §16.10.3, and gives the diagonal argument for necessity. The transverse-disk proof and the affine-action illustration above are supplied here.
- Jan Kubarski, [“Some generalization of Godement’s theorem on division”](https://www.dml.cz/bitstream/handle/10338.dmlcz/701415/WSGP_07-1987-1_13.pdf#page=2), *Rendiconti del Circolo Matematico di Palermo*, Ser. II, Suppl. 16 (1987), pp. 119–124, Theorem 1, p. 119. This is the general equivalence-relation criterion used in the alternative argument.
