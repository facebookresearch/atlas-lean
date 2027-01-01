# Three ranges of polydegree stratum inclusions

Let $G$ be the group of polynomial maps $\mathbb A^2_{\mathbb C}\to\mathbb A^2_{\mathbb C}$ with polynomial inverses. Let $A$ be the group of invertible affine maps and $B$ the triangular subgroup of maps $(X,Y)\mapsto(aX+P(Y),bY+c)$, where $a,b\in\mathbb C^\times$, $c\in\mathbb C$ and $P\in\mathbb C[Y]$.

In a reduced Jung–van der Kulk factorization, write an automorphism as $\alpha_0\tau_1\alpha_1\cdots\tau_k\alpha_k$ with affine $\alpha_i$ and nonaffine triangular $\tau_i$; the interior affine factors lie outside $B$. Its **polydegree** is the ordered tuple $(\deg\tau_1,\ldots,\deg\tau_k)$, independent of the reduced factorization. The degree of a polynomial map is the maximum of the total degrees of its coordinates. Write $G_{(d_1,\ldots,d_k)}$ for the subset of $G$ with precisely that polydegree.

Give $G$ its Zariski ind-topology. For each degree bound $N$, the automorphisms of degree at most $N$ form a stage with its Zariski topology in the coefficients of the two coordinate polynomials. A subset of $G$ is closed if its intersection with every stage is closed there. A bar denotes closure in $G$ for this topology.

**Theorem 13(a)–(c) (Lewis–Perry–Straub).** For integers $d,e$ in any of the following ranges,

- $e=3$ and $2\le d<50$;
- $e=4$ and $2\le d<20$;
- $e=5$ and $2\le d\le12$,

one has

$$
G_{(d+e)}\ \subseteq\ \overline{G_{(d,e+1)}}.
$$

The left-hand stratum has polydegree of length one. On the right, $d$ is the first triangular degree and $e+1$ the second. These are sufficient ranges; the statement does not exclude further inclusions outside them.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) describes maps by their polynomial coordinates; [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) substitutes coordinate polynomials when composing the factors.
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md) gives the group construction $A*_{A\cap B}B$; the Jung–van der Kulk theorem as recalled in §1 (v1, p. 1) makes the reduced sequence of triangular degrees well-defined for $G$.
- Each bounded-degree stage has the [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) from its affine coefficient space, where [Zariski Closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md) is polynomial zero-locus closure; the bar in Theorem 13 denotes [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) in $G$, whose closed sets are tested on every stage (§1, v1, pp. 1–2).

## Proof depends on

- Theorem 3 gives the inclusion if the [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md) for $(g_{d,e},\ldots,g_{d+e-1,e})$ is a [Maximal ideal of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) in $\mathbb Q[x_1,\ldots,x_e]$ and $a_{d,e}\notin\sqrt{(g_{d,e},\ldots,g_{d+e-2,e})}$, with the coefficient polynomials and minor as in §1.1 (v1, pp. 2–3).
- Lemma 12 carries this criterion from $e-1$ to $e$ by testing $x_e$ in two radicals: that of the full list and that of the shorter list with $a_{d,e}$ adjoined (§3.1, v1, p. 9).
- Lewis, Perry and Straub report [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md) computations verifying those tests in the three stated ranges, using Sage with Magma and independent Mathematica checks for some cases (§3.1, v1, p. 9).
- [The ideal criterion for polydegree stratum inclusion](ideal-criterion-for-stratum-inclusion.md)
- [Lifting the polydegree ideal condition by one variable](lifting-the-polydegree-ideal-condition.md)

## Expansion


The coefficient polynomials, determinant, and ideal condition are now explicit, as are the criteria for passing from the ideal condition to stratum closure and lifting it by one variable. To complete the proof of the three ranges, explain the degeneration construction behind the specialization criterion and give the induction base cases and the finite Gröbner-basis checks reported in §3.1.

## Sources

- Drew Lewis, Kaitlyn Perry and Armin Straub, [*An algorithmic approach to the Polydegree Conjecture for plane polynomial automorphisms*](https://doi.org/10.1016/j.jpaa.2019.04.002), *J. Pure Appl. Algebra* **223** (2019), no. 12, 5346–5359. Locators for [arXiv:1809.09681v1](https://arxiv.org/pdf/1809.09681v1): §1, pp. 1–2 for the factorization, strata and topology; §§1.1–1.2, pp. 2–3 for the coefficient criterion and Theorem 3; §3.1, p. 9 for Lemma 12 and Theorem 13(a)–(c).
