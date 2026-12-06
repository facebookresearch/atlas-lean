# Quillen's fiber theorem B

Let $F:C\to D$ be a functor of small ordinary categories. For every arrow
$\alpha:d\to d'$, suppose the precomposition functor
$\alpha^*:(d'\downarrow F)\to(d\downarrow F)$ induces a homotopy equivalence on
geometric realizations of nerves. Then, for every object $d$, the sequence
$B(d\downarrow F)\to BC\xrightarrow{BF}BD$ is a homotopy-fiber sequence over $d$,
where $B=|N(-)|$ and the comma objects are arrows $d\to F(c)$.

## Proof sketch

Use the bisimplicial comma construction over $N(D^{\mathrm{op}})$. The assumed
transition equivalences give the homotopy-fiber identification by the source's
bisimplicial fiber theorem. Compare its diagonal realization with $BC$ and identify
the fiber inclusion with the forgetful comma functor. Reversal of simplices identifies
$B(D^{\mathrm{op}})$ with $BD$.

## Depends on

- [Categories](../../../categories-and-functors/category.md)
- [Functors](../../../categories-and-functors/functor.md)
- [Geometric realization of simplicial sets](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)
- [Homotopy fibers of continuous maps](../../../../Topology/categorical-topology/compact-open-homotopy-pullbacks/homotopy-fiber.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), IV Theorem 3.8 and its proof using Theorem 3.6.1 and Example 3.6.2; §3.7 for the comma categories. Corollary 3.8.1 is the pre-fibered specialization.

## Expansion

1. Construct the ordinary comma categories and their contravariant transition functors, the ordinary nerve and its functorial realization.
2. Construct the bisimplicial comma object and its diagonal comparison with $BC$ (Weibel IV Example 3.6.2).
3. Supply the bisimplicial homotopy-fiber theorem under the transition-equivalence hypotheses (IV Theorem 3.6.1), and transport that fiber sequence through the diagonal and opposite-category comparisons.

The exact theorem is source-settled; these genuine construction and proof supports remain required.
