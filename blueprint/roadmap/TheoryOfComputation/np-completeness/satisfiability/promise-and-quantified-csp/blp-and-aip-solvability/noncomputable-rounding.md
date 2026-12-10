# AIP and BLP can lack a computable minion rounding rule

For each $\mathcal Q\in\{\mathrm{AIP},\mathrm{BLP}\}$ there is a finite template $(\mathbb A,\mathbb B)\in\mathcal S^{\mathcal Q}_2$ for which a minion homomorphism $\mathscr M_{\mathcal Q}\to\mathrm{Pol}(\mathbb A,\mathbb B)$ exists, but **none is computable**. The template may depend on $\mathcal Q$. Coefficient vectors have the plain encoding: integers in decimal, rationals as reduced fractions, and tuples as delimited lists. Polymorphisms between the finite domains may be given by their tables.

Why is this a rounding obstruction? Enumerate $A$ as $(a_1,\ldots,a_d)$. For a solution of the relaxation, the coefficients at a vertex form a $d$-ary vector $f_v$. A single minion homomorphism $\xi$ would assign the vertex the value $\xi(f_v)(a_1,\ldots,a_d)$. Minor preservation makes the vertex values agree with the images of constraint tuples. What the theorem rules out is a computable $\xi$ on the whole minion. It does not rule out finding a map $\mathbb I\to\mathbb B$ by exhaustive search on any finite accepted instance. Nor is the noncomputability assertion made for BLP+AIP.

## Expansion

For the two quadrant interpretations (§§9.1.2 and 9.2.2), construct the computable map from the grid into the interpreted structure. Show, as in Theorem 8.3, how a computable minion homomorphism for the resulting finite template would compute a tiling of the tile system from Proposition 4.2(3).

## Depends on

- [Relaxation solvability and the families of templates](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)
- [Minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Proof depends on

- [The minion characterization of relaxation solvability](minion-characterization.md)
- [A tile system with no computable quadrant tiling](noncomputable-quadrant-tiling.md)
- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2 (encoding after Theorem 2.1), Theorems 3.1(4), 3.2(4) and 8.3; §10 on search versus decision.
