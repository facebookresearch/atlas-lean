# Lie coefficients and ideal filtrations

Let R be a commutative ring and L an R-Lie algebra. The Chevalley–Eilenberg
complex relates Lie coefficients to the enveloping algebra U_R(L). Its formulas
combine the coefficient action, the Lie bracket, exterior powers, and their
alternating signs.

For a left U_R(L)-module M, cohomology uses Hom_R(ΛⁿL, M). For a right module N,
homology uses $N\otimes_R\Lambda^nL$. Left-module versions of homology must specify their
conversion of the action and signs. Projectivity and scalar change enter through
these actual terms, rather than through a choice of basis.

## Expansion

### Mathematical dependency scaffold

1. Retain the CE differential, its augmentation, and the induced coefficient
   maps. Construct the enveloping resolution from $U_R(L)\otimes_R\Lambda^nL$ with its
   original action and bracket terms.
2. Use projectivity of L over R to obtain projective exterior and induced terms
   and the augmentation comparison. This is the model for enveloping-algebra
   computation, without requiring L to be free.
3. Transport the CE-to-Ext and derived coefficient comparisons through that
   projective resolution. Preserve the Hom coordinates and all natural maps;
   the free-Lie form is its specialization.
4. Construct scalar-change and coefficient-change maps on the CE complex and
   state the extra hypotheses needed by any homology or cohomology base-change
   isomorphism.
5. For an ideal I in L, filter the original CE complex and construct the quotient
   action on ideal homology. Use the first-quadrant spectral sequence to identify
   the successive homology terms and abutment.

### Projective-Lie computation

For R-projective L, the desired natural comparisons are

$$
H^n_{\mathrm{CE}}(L,M)\cong\operatorname{Ext}^n_{U_R(L)}(R,M),\qquad
H_n^{\mathrm{CE}}(L,N)\cong\operatorname{Tor}^{U_R(L)}_n(N,R).
$$

Construct these maps from the projective enveloping resolution and identify them
on actual cocycles or cycles. The augmentation and resolution comparison must
retain the same CE complex. Arbitrary coefficient modules remain part of the
scope; freeness of L is not substituted for the projectivity hypothesis.

Show compatibility with coefficient composition and the connecting maps of a
short exact coefficient sequence. For cohomology, the exactness needed to form
the sequence follows from projectivity of the relevant exterior powers. Keep
that explanation attached to the coefficient comparison.

### Scalar and Lie maps

A ring map R → S and a compatible Lie map induce maps through the exterior
terms, enveloping algebra, and coefficients. Construct their composition laws
before asserting invertibility of a base-change comparison.

For homology, derived scalar extension and flat ordinary scalar extension have
different computation statements. For cohomology, the map from scalar extension
of Hom_R(ΛⁿL, M) to the corresponding Hom over S requires additional conditions
to be an isomorphism. Finite projectivity of the exterior term is a suitable
condition; arbitrary projectivity alone does not justify commuting Hom with
scalar extension.

Each comparison must state its module finiteness, flatness, or derived tensor
conditions explicitly. The scalar ring, Lie module, and coefficient module are
independent inputs throughout.

### Ideal filtration and Hochschild–Serre

For an exact sequence of Lie algebras

$$
0\longrightarrow I\longrightarrow L\longrightarrow Q\longrightarrow0,
$$

filter ΛⁿL by the number of factors from I. An initial ring-general theorem can
assume I and Q are projective as R-modules. An R-linear splitting then supports
the associated graded computation, but no Lie-compatible splitting is imposed.

The action of I on its own coefficient homology is nullhomotopic through actual
inner-action homotopies. Use those homotopies to show that the L-action descends
to Q. Identify the spectral sequence as

$$
E^2_{p,q}=H_p^{\mathrm{CE}}(Q,H_q^{\mathrm{CE}}(I,N))
\Longrightarrow H_{p+q}^{\mathrm{CE}}(L,N).
$$

Construct its edge and transgression maps from the filtered complex. Prove
naturality for compatible ideal pairs and coefficient maps. The finite
first-quadrant filtration in each total degree gives the initial convergence
route; completed or unbounded variants require their own convergence conditions.

### Exit criteria

- Projective-Lie CE computation uses the original augmented enveloping complex,
  with natural Ext and Tor comparisons characterized on classes.
- Arbitrary coefficients are retained, and the free-Lie comparisons are
  consequences of the projective statements.
- Scalar comparison states its Hom, exterior, and tensor hypotheses and respects
  the actual coefficient and Lie maps.
- The ideal filtration derives the quotient action, E² identification, edge
  maps, and abutment from CE data without an assumed Lie splitting.
- Examples include a nontrivial coefficient action, a nonfree projective input
  where available, and an ideal pair with a detectable transgression.

## Depends on

- [The derived category](../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Tensor product of complexes](../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [The comparison with derived Ext](../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)
- [Universal enveloping algebras](universal-enveloping-algebra.md)

## Proof depends on

- [Exact homology sequences](../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [Increasing homological spectral sequence indexing](../../CategoryTheory/homological-algebra/spectral-sequences/core-e-increasing-homological-nat.md)

## Sources

- G. S. Rinehart, [*Differential forms on general commutative algebras*](https://doi.org/10.1090/S0002-9947-1963-0154906-3), Transactions of the American Mathematical Society, 1963, for projective Lie–Rinehart resolutions and their homology; the zero-anchor case gives the projective-Lie comparison.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Lie Algebras” and “Extensions”.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Lie Algebra Homology and Cohomology”.
