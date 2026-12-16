# Open mapping theorem for Fréchet spaces

Let $E$ and $F$ be Fréchet spaces over the same field $\mathbb K=\mathbb R$ or $\mathbb C$: they are locally convex topological vector spaces whose topologies are induced by complete translation-invariant metrics. Over the reals, this is a space of type (F) with the additional requirement of local convexity; type (F) alone does not require it. Neither a defining norm nor a countable dense subset is required. Completeness is for the additive uniformity; it is not a claim about every metric inducing the topology.

**Open mapping theorem.** A surjective continuous linear map $T:E\to F$ takes every open subset of $E$ to an open subset of $F$. In particular, for $N=\ker T$, the map $x+N\mapsto Tx$ is a linear homeomorphism from $E/N$, with its quotient topology, onto $F$. The kernel is closed, and the quotient is again Fréchet. If $T$ is continuous and linear but not surjective, its range is meagre **in $F$**. It need not be closed. The zero map is included: it is surjective exactly when $F=\{0\}$.

## Why images of neighbourhoods are neighbourhoods

Choose complete translation-invariant metrics. Suppose that $T(E)$ is not meagre; this holds in particular when $T$ is onto, by the Baire category theorem in $F$. For each zero-neighbourhood $U$ in $E$, choose a symmetric zero-neighbourhood $V$ with $V-V\subset U$. Since $x/n\to0$ for each $x$, the sets $nT(V)$, $n=1,2,\ldots$, cover the range. Thus $\overline{T(V)}$ has interior: otherwise these dilates would all be nowhere dense. Subtract an interior point from that interior. This gives a neighbourhood of zero in $\overline{T(V)}-\overline{T(V)}\subseteq\overline{T(U)}$.

The closure in this conclusion matters. To remove it, fix $r>0$ and put $U_j=B_E(0,2^{-j-2}r)$ for $j\ge0$. Choose open zero-neighbourhoods $W_j\subseteq\overline{T(U_j)}\cap B_F(0,2^{-j})$. For $y\in W_0$, start with $y_0=y$. Given $y_j\in W_j$, choose $x_j\in U_j$ so that $y_{j+1}=y_j-Tx_j\in W_{j+1}$; this is possible because $y_j\in\overline{T(U_j)}$. The partial sums of the $x_j$ are Cauchy by translation invariance and the summable radii. Their limit $x$ has distance at most $r/2$ from zero, and $Tx=y$ by continuity since $y_j\to0$. Thus $T(B_E(0,r))$ contains $W_0$. Translation gives openness, and a linear subspace containing a zero-neighbourhood is all of $F$. This proves both the surjective theorem and the proper-range assertion. For the quotient conclusion, if $q:E\to E/N$ is the projection and $O\subset E/N$ is open, the induced bijection sends $O$ to $T(q^{-1}O)$, an open set; continuity follows from the quotient topology.

## Inverses and closed graphs

A continuous linear bijection between Fréchet spaces therefore has continuous inverse. For two complete norms on one vector space, apply this to the identity: a bound $\|x\|_2\le C\|x\|_1$ implies a bound in the reverse direction. This is the [Banach-space special case](../../../operator-theory/bounded-operators/uniform-boundedness-and-open-mapping/open-mapping-theorem-banach.md).

For an everywhere-defined linear map $S:E\to F$, continuity is equivalent to its graph being closed in $E\times F$. The forward implication needs only continuity and a Hausdorff target. Conversely, a closed graph is a closed linear subspace of a Fréchet product, hence Fréchet. Its first projection is a continuous linear bijection onto $E$; composing the inverse with the second projection gives $S$. Since the product is metrizable, translating differences gives the equivalent test: whenever $x_n\to0$ and $Sx_n\to y$, one has $y=0$.

Consequently $S$ is continuous for the given topologies if and only if it is continuous from $\sigma(E,E')$ to $\sigma(F,F')$, where the primes denote continuous linear duals. In one direction, compose each element of $F'$ with $S$. In the other, in the sequential graph test the images converge weakly both to $0$ and to $y$. If $y\ne0$, Hahn–Banach separation on the underlying real space gives a continuous real linear functional $u$ with $u(y)\ne0$: separate $y$ from an open convex neighbourhood of zero not containing it. Over the complex field, $\ell(x)=u(x)-i u(ix)$ is continuous and complex linear, with $\operatorname{Re}\ell(y)=u(y)\ne0$. Thus the continuous dual separates $y$ from zero over either field, contradicting the two weak limits. Hence $y=0$. This argument uses metrizability of the **original** product, not of either weak topology.

## Depends on

- [Spaces of type (F)](is-type-f.md)
- [Completeness](../../../../Topology/uniform-spaces/complete-space.md)
- [Linear maps](../../../../Algebra/modules/linear-map.md)
- [Continuity](../../../../Topology/topological-spaces/continuous-map.md)
- [Open maps](../../../../Topology/topological-spaces/open-and-closed-sets/open-map.md)
- [Closed linear subspaces](../../../../Topology/topological-modules/closed-linear-subspace.md)
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Continuous dual](../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Baire category theorem](../../../../Topology/general-topology/baire-category-theorem.md)
- [Hahn–Banach separation](../hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, preliminary course notes, 2008–2009, [Theorem 6.26 and its proper-range remark, Corollaries 6.27–6.28, Theorem 6.29 and Proposition 6.30, pp. 197–199](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=197).
- Same notes, [Definition 3.15 and Propositions 3.16–3.17, pp. 113–115](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=113); [solution of E.45(i), pp. 119–120](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=119), on closed-subspace quotients; [E.77, fourth part, solution p. 293](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=293), on graphs of continuous maps into Hausdorff spaces.
