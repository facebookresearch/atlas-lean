# Reduced free sheaves and the Dold–Kan adjunction

Let $k$ be a field and let $\mathcal C$ be the category of Nisnevich sheaves of abelian groups on a small skeleton of the smooth separated finite-type site $\mathrm{Sm}/k$. For a pointed simplicial presheaf $X$, let $L(X)=\widetilde{\mathbb Z}X$ be the simplicial abelian sheaf obtained by taking the free abelian presheaf on each degree, imposing $[*]=0$, and sheafifying. If $M$ is a simplicial abelian sheaf, let $U(M)$ be its underlying simplicial presheaf pointed by zero. Then

$$
\operatorname{Hom}_{s\mathrm{PSh}_\bullet}(X,U(M))
\cong\operatorname{Hom}_{s\mathcal C}(L(X),M).
$$

The counit sends the class of a section $m$ to $m$. Write $C_*(X)=N L(X)$ for normalized chains in cochain degrees $-n$, extended by zero in positive degrees. For every cochain complex $C$ and $p\in\mathbb Z$, set
$K(C,p)=U\Gamma\tau_{\leq0}(C[p])$, where good truncation has degree-zero term $\ker(d:C[p]^0\to C[p]^1)$ and degree $-n$ is read as chain degree $n$. The composite adjunction gives

$$
\operatorname{Hom}_{s\mathrm{PSh}_\bullet}(X,K(C,p))
\cong\operatorname{Hom}_{\mathrm{Ch}(\mathcal C)}(C_*(X),C[p]).
$$

Its evaluation map $\epsilon:C_*(K(C,p))\to C[p]$ is the reduced-free counit followed by the Dold–Kan counit and the inclusion of good truncation.

## Construction

Apply the reduced-free universal property and the sheafification adjunction in each simplicial degree. Their counit evaluates each pointed generator. Compose with the normalized-chain/Dold–Kan equivalence and the right adjoint good truncation to the embedding of nonpositive complexes. The displayed formula follows for all integer shifts.

## Depends on

- [Reduced free simplicial presheaf data](../../../not-yet-classified/reduced-motivic-cohomology-models/reduced-free-nis-system.md)
- [The underlying zero-point simplicial module functor](../../../not-yet-classified/pointed-motivic-models/pointed-simplicial-module-functor.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [published source](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), section 2, the definition of $A(q)$ and $K(p,q,A)$ on page 3, and equation (2.9) in the proof of Theorem 2.4 on page 5. The standing convention is a perfect base field and separated smooth schemes.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [published source](https://www.claymath.org/library/monographs/cmim02c.pdf), Lecture 2, Definition 2.14 and the normalized Dold–Kan complex on pages 16–17; Lecture 10 for derived morphisms.
- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the Dold–Kan equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/DoldKan/Equivalence.lean), the equivalence for abelian categories with normalized Moore functor and inverse $\Gamma$.

## Expansion

Supply three construction packages: the reduced-free sheaf/underlying-zero-point adjunction, using exact Nisnevich sheafification and sectionwise evaluation; the normalized-chain/Dold–Kan equivalence for the abelian sheaf category; and the nonpositive-complex/good-truncation adjunction, with its degree-zero kernel and inclusion. Assemble the equivalence with the two adjunctions and identify the resulting counit. When these functors are supplied through specified realizations, verify their isomorphisms commute with faces, restrictions and coefficient maps before transporting the adjunction and its counit.
