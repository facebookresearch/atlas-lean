# Smooth functions embed manifolds fully faithfully

Let Mf be the category of finite-dimensional real smooth manifolds without
boundary, Hausdorff and second countable, and smooth maps. Precomposition
defines a functor

$$
C^\infty(-):\mathrm{Mf}\longrightarrow(C^\infty\mathrm{Ring})^{\mathrm{op}},
\qquad (f:M\to N)\longmapsto(f^*:h\mapsto h\circ f).
$$

This functor is full and faithful. Thus for M,N ∈ Mf, precomposition gives a
bijection from smooth maps M → N to C∞-homomorphisms C∞(N) → C∞(M).
The same bijection holds for unital ℝ-algebra homomorphisms: every such map
between these function rings preserves all smooth operations and is induced
by a unique smooth manifold map. This stronger formulation is the full
faithfulness into the opposite category of ℝ-algebras.

## Depends on

- [C∞-ring](../c-infinity-ring.md)
- [C^n manifolds with corners](../../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)

## Proof depends on

- [Real points of C∞(M) are evaluations](real-points-of-smooth-function-rings.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Corollary III.5.8 and its proof,
  using Theorem III.5.7.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  Proposition 0.7 and Corollaire 3 of Proposition 0.2.
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
