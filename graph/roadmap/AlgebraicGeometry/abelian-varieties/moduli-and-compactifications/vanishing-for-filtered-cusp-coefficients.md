# Vanishing for filtered cusp coefficients

Let $(A,\mathfrak m)$ be a Noetherian local ring and $f:C\to\operatorname{Spec} A$ proper and flat. Suppose the geometric closed fibre is nonempty, reduced and has only positive-dimensional irreducible components. Let $P$ be a line bundle ample on each component of that geometric fibre. Let $E$ be a quasi-coherent sheaf on $C$ with a finite exhaustive filtration starting at zero, whose quotients are of the form $f^*\widetilde M$ for arbitrary $A$-modules $M$. Then for each $m>0$,

$$\Gamma(C,P^{-m}\otimes E)=0.$$

No finiteness or flatness of the coefficient modules is required.

## Depends on

- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Proper morphisms of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Ample line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md), in the formulation by global generation of high twists.

## Proof depends on

- [Negative weight lines on a geometric cusp fibre](negative-weight-lines-on-a-geometric-cusp-fibre.md)
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for flat base change of global sections on quasi-compact quasi-separated schemes.
- [Tensoring with a flat module preserves exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for pullback of the coefficient filtration.
- [Krull’s intersection theorem for finite modules over a Noetherian local ring](../../../RingTheory/local-rings/adic-and-derived-completion/krull-intersection-theorem.md), on the stalks along the closed fibre.
- [The sheaf condition](../../../Topology/sheaves-on-spaces/sheaf-condition-and-gluing-of-sections/the-sheaf-condition-for-presheaves-on-a-space.md), for gluing sections.

## Expansion

Check the flatness and fibre hypotheses on the parameter space before applying this criterion. First treat a finite module $M$ modulo $\mathfrak m^j$ by its filtration with residue-vector-space quotients. Use Krull intersection at the closed fibre and properness. For arbitrary $M$, use finite submodules on a finite affine cover and flatness to retain injectivity. Finally pass up the filtration of $E$.

## Sources

- K.-W. Lan, *Integral models of toroidal compactifications with projective cone decompositions*, for the extension problem. This is an auxiliary criterion, not a statement of the PEL comparison theorem.
