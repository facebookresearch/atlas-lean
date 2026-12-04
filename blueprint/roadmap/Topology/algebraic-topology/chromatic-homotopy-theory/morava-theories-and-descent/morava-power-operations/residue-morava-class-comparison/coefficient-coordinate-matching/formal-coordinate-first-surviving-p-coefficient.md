# First surviving p-series coefficient under a coordinate isomorphism

Let F and G be one-dimensional commutative formal group laws over a commutative ring A, let p be a prime, and let \(g:F\to G\) be an isomorphism with \(g(x)=a x+O(x^2)\), where a is a unit. If \([p]_G(x)=b x^d+O(x^{d+1})\) and every coefficient below d is zero, for \(d\ge1\), then \([p]_F(x)=a^{d-1}b x^d+O(x^{d+1})\), with all lower coefficients zero. For a strict isomorphism, a=1 and that coefficient is unchanged. A is allowed to have nilpotents or p-torsion.

## Proof sketch

The formal-group isomorphism identity implies \(g([p]_F(x))=[p]_G(g(x))\), by induction on the p-fold formal sum. Thus \([p]_F=g^{-1}\circ[p]_G\circ g\). The inner substitution has coefficient \(b a^d\) in degree d and no lower terms. The inverse begins \(a^{-1}x\), and its higher powers have order at least 2d, so the outer substitution multiplies that coefficient by \(a^{-1}\). All coefficient calculations are finite in each degree and valid over any commutative ring; no field-height classification or logarithm is used.

## Depends on

- [formal group law](../../../../../../../RingTheory/formal-power-series/formal-group-law.md)
- [law iso](../../../../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)

## Sources

- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, 2nd ed., AMS Chelsea, 2004. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Appendix A2, §1, formal-group homomorphisms and coordinate isomorphisms; apply their defining identity to the p-series.
- C. Rezk, Notes on the Hopkins–Miller theorem, Contemporary Mathematics 220 (1998), 313–366. — [checked source](https://doi.org/10.1090/conm/220/03107), §3, formal-group homomorphisms/isomorphisms, printed pp. 315–316; the coefficient computation is the stated direct consequence of the defining identity.
