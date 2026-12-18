# Local hypersurface pieces with connected regular loci

Every pure codimension-one analytic germ $(X,p)$ has a representative in some neighborhood $U$ of $p$ that is a finite union $X=X_1\cup\cdots\cup X_k$. Each $X_j$ is an analytic subvariety of $U$ of pure codimension one whose regular locus is connected. A regular point here is one where the set is locally a holomorphic graph in suitable coordinate order. The conclusion is about a choice of neighborhood and representative; it does not claim that the pieces are disjoint at singular points.

## Depends on

- [Holomorphic Germs At](../../rings-of-convergent-power-series/holomorphic-germs-at.md)
- [Zero Set](../../analytic-nullstellensatz/zero-set.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A pure codimension-one analytic germ has one equation generating its vanishing ideal](one-equation-generating-the-vanishing-ideal.md)
- [Is Connected set Of ne zero](../is-connected-set-of-ne-zero.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [A polydisc with permitted whole-plane factors](../../wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md)

## Expansion

- Choose coordinates with $p=0$ and a sufficiently small centered [polydisc](../../wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md) $U'\times D\subset\mathbb C^{n-1}\times\mathbb C$, with $D$ bounded. Represent $X$ there as the zero set of a Weierstrass polynomial $P$ of degree $m$ in the last coordinate with all its roots in $D$. Let $r(z')$ count the **distinct** roots of $P(z',\cdot)$, let $r_*=\max_{U'}r$ and put $E=\{z'\in U':r(z')<r_*\}$. This is not in general the zero set of the ordinary discriminant: for $P(w)=w^3$, $r_*=1$ and $E$ is empty (compare Lebl, §6.6, proof of Theorem 6.6.1, p. 188).
- Prove that $X\setminus(E\times D)$ has at most $m$ topological components (Lebl, 2026, §6.6, proof of Theorem 6.6.1, pp. 188–189).
- Prove that for each topological component $X'$ of $X\setminus(E\times D)$ there is a monic polynomial $F\in\mathcal O(U')[z_n]$ whose zero set in $U'\times D$ is the closure of $X'$ in $U'\times D$ (Lebl, 2026, §6.6, proof of Theorem 6.6.1, p. 188).
- Prove that no nonempty relatively open subset of $X_{\mathrm{reg}}$ lies in $E\times D$. Follow the argument in Lebl, §6.6, proof of Theorem 6.6.1, p. 189, supplying separately the auxiliary exercise invoked there.
- Prove that the closure of $X\setminus(E\times D)$ in $U'\times D$ contains $X$ (Lebl, 2026, §6.6, proof of Theorem 6.6.1, p. 189).
- Prove that the zero set of a holomorphic function on a domain in $\mathbb C^n$ that is neither empty nor the whole domain is a subvariety of pure codimension one (Lebl, 2026, §6.5, Theorem 6.5.9, p. 187, and §1.6, Theorem 1.6.2, p. 42).
- Prove that each topological component $X'$ of $X\setminus(E\times D)$ is a connected dense subset of the regular locus of its closure in $U'\times D$ (stated without proof in Lebl, 2026, §6.6, proof of Corollary 6.6.3, p. 189).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.6, Corollary 6.6.3 and proof, p. 189, using the component construction on pp. 188–189.
- Read in the author-hosted v4.5 copy, https://www.jirka.org/scv/scv.pdf (SHA-256 f64e4f8bb49adbe770fa5db59a83bd9d15b7ce8db674e001abecb5c79c1c25b4); step locators follow its printed page numbers.
