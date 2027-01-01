# Currents of integration and the support theorems

This node is still to be broken down. It covers the facts about currents on complex manifolds on which
the [Poincaré–Lelong formula](poincare-lelong-formula.md) and its integrated form rest.

Let $X$ be a complex manifold of dimension $n$ and $A \subset X$ a closed analytic subset of pure
dimension $p$. Integration over the regular locus, $\langle [A], \alpha \rangle = \int_{A_{\mathrm{reg}}}
\alpha$ for smooth compactly supported $(p, p)$-forms $\alpha$, converges and defines a closed positive
current $[A]$ of bidimension $(p, p)$ (Lelong). A closed current of order zero and bidimension $(p, p)$
supported in an analytic set of dimension less than $p$ is zero; a closed current of order zero of
bidimension $(p, p)$ supported in $A$ is a combination $\sum_j \lambda_j [A_j]$ of the currents of the
irreducible components of $A$, with constant coefficients (support theorems).

## Depends on

Its statement uses the notions listed under Expansion.

- [Analytic sets in manifold charts](../../hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/is-analytic-set.md),
  for the local equations of $A$
- [Regular and singular points](../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/regular-point-as-a-holomorphic-graph.md),
  for $A_{\mathrm{reg}}$ and $A_{\mathrm{sing}}$ in charts
- [Dimension and pure dimension](../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/dimension-and-pure-dimension.md),
  in charts meeting $A$
- [Irreducibility relative to analytic sets](../../hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/irreducible-analytic.md),
  for the analytic components $A_j$
- [Integration of compactly supported top forms](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md),
  for the real and imaginary parts of the restriction to $A_{\mathrm{reg}}$ when the test form is
  supported away from $A_{\mathrm{sing}}$

## Proof depends on

Its proof uses the inputs listed under Expansion.

- [Stokes’ theorem](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md),
  for closedness off $A_{\mathrm{sing}}$ when $p>0$
- [Plurisubharmonicity on an open set](../../../Analysis/complex-analysis/several-complex-variables/complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-on-an-open-set.md),
  for the local weights defining the exceptional set in the Skoda–El Mir theorem
- [Recovery of a measure from its logarithmic potential](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/laplacian-of-the-logarithmic-potential.md),
  with the unit mass at zero, for the scalar distributional identity on $\mathbb C$
- [Complex Hessian](../../../Analysis/complex-analysis/several-complex-variables/complex-hessian/complex-hessian.md),
  for the mixed derivative of a real test function in the one-variable fundamental solution

## Expansion

A good expansion has pages for:

- currents on manifolds, their derivatives defined by duality, push-forwards by proper maps and
  pull-backs by submersions (Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §2);
- positive forms and positive currents (Chapter III, §1);
- Lelong's theorem on currents of integration, with the local finiteness of the volume of
  $A_{\mathrm{reg}}$ near $A_{\mathrm{sing}}$ (Chapter III, (2.5)–(2.7)), and the Skoda–El Mir
  extension theorem (Demailly, *Analytic Methods*, Theorem (1.18));
- the first and second support theorems and their corollaries (Chapter III, (2.10)–(2.14));
- the fundamental solution $\frac{i}{\pi} \partial\bar\partial \log |z| = \delta_0$ on $\mathbb{C}$
  (Chapter I, Corollary 3.4).

A good expansion also states and links:

- closed analytic subsets of complex manifolds, their regular loci and currents on complex manifolds
  (Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §2, and Chapter II, §4), for
  the statement
- decomposable test forms and the finite ramified projections of $A$ onto coordinate subspaces
  (Chapter II, Proposition (4.8) and the local parametrization theorem (4.19), which the proof of
  Chapter III, (2.6), cites as II.3.8 and II.3.19), for the local finiteness of the volume of
  $A_{\mathrm{reg}}$ near $A_{\mathrm{sing}}$ in Lelong's theorem (Chapter III, (2.6)–(2.7)), whose
  closedness of $[A]$ comes from the Skoda–El Mir extension theorem across the pluripolar set
  $A_{\mathrm{sing}}$
- the local structure of currents of order zero along a submanifold and their normal order, for the
  support theorems (Chapter III, (2.10)–(2.14))
- compatibility of the test-form definition with [real currents](../../hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-currents/current.md)
  and their [differential by duality](../../hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-currents/differential-functional.md) on compact complex manifolds
- analyticity and dimension drop of the singular locus in arbitrary codimension, beyond the
  [hypersurface case](../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/singular-locus-of-a-hypersurface.md), and local complete pluripolarity of $A_{\mathrm{sing}}$
- the passage from [finite decompositions of analytic germs](../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/irreducible-germs-and-plane-branches/finite-irreducible-decomposition.md)
  to the locally finite family of global components $A_j$, and connectedness of each
  $A_j\cap A_{\mathrm{reg}}$ for the constancy of the coefficients
- the sign and normalization relating the one-variable current identity to
  [Green’s formula for compactly supported tests](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/fundamental-solution-tested-against-a-laplacian.md)
  for the kernel of $-\Delta$ in real dimension two

## Sources

- J.-P. Demailly, *Complex Analytic and Differential Geometry*, version of 21 June 2012,
  <https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf>: Chapter I, §2 and
  Corollary 3.4; Chapter III, §1, (2.5)–(2.7), First theorem of support (2.10), Corollary (2.11),
  Second theorem of support (2.13) and Corollary (2.14), pp. 140–143.
- J.-P. Demailly, *Analytic Methods in Algebraic Geometry*, Surveys of Modern Mathematics 1, Higher
  Education Press and International Press, 2012; author's version of July 2011,
  <https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/analmeth_book.pdf>: (1.17)
  (currents of integration), p. 10, and Theorem (1.18) (Skoda–El Mir), p. 11.
