# Euler characteristic of the Mumford bundle

Let $A$ be an abelian variety of dimension $g$ over an algebraically closed field, $L$ a line bundle on $A$, and $m,p_1,p_2:A\times A\to A$ the addition and projection maps. For the Mumford bundle

$$
\Lambda(L)=m^*L\otimes p_1^*L^{-1}\otimes p_2^*L^{-1}
$$

one has $\chi(A\times A,\Lambda(L))=(-1)^g\chi(A,L)^2$. There is no assumption on the kernel of the associated homomorphism.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A,L)$
- [Truncated Euler](../../varieties-and-projective-geometry/rational-maps-and-birational-maps/divisor-dynamics/truncated-euler.md), for the Euler characteristic
- The Euler characteristic $\chi(X,F)$ is the alternating sum of the dimensions of the coherent cohomology groups of $F$ on $X$.

## Proof depends on

- [Riemann–Roch for a line bundle on an abelian variety](riemann-roch-for-a-line-bundle.md).
- [Projection formula for intersection numbers](../../birational-geometry/positivity-of-line-bundles/intersection-numbers-of-nef-line-bundles.md), item 5, for arbitrary line bundles, including the case of a drop in dimension.
- [The theorem of the cube](theorem-of-the-cube.md), for biadditivity of the Mumford bundle and the formula for pullback by multiplication by an integer.
- [Degree of multiplication by a positive integer](isogenies-over-a-field/degree-of-multiplication-by-n.md).
- Euler characteristics multiply for external tensor products by the coherent Künneth formula.
- [Fibre rank of a composite of finite flat morphisms](../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md), for the square of the sum-and-difference map.
- [Characterizations of isogenies of abelian varieties](isogenies-over-a-field/characterizations-of-isogenies.md), since the square is surjective and the source and target have equal dimension.

## Expansion

Check the normalization of $\Lambda$ against the source. Put $S=L\otimes[-1]^*L$. Pull back by $(x,y)\mapsto(x+y,x-y)$ to obtain $S\boxtimes S^{-1}$. Compute the degree of this map by squaring it, also in characteristic two. Derive $\chi(S)=2^g\chi(L)$ by comparing leading coefficients in the intersection formula for $[n]^*L$.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), for the setting of the degree formula.
