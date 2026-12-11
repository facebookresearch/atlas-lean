# Ext groups of commutative algebraic groups and their pairing with Galois cohomology

Let $k$ be a field, $k^s$ a separable closure and $G = \operatorname{Gal}(k^s/k)$. The commutative algebraic group schemes
over $k$ form an abelian category $\mathrm{Gp}_k$. For objects $A$ and $B$ of $\mathrm{Gp}_k$, $\operatorname{Ext}^r_k(A, B)$ is
the set of equivalence classes of $r$-fold extensions of $A$ by $B$ in $\mathrm{Gp}_k$. For an object $A$ of
$\mathrm{Gp}_k$, $A(k^s)$ is a discrete $G$-module, and $H^r(k, A)$ denotes $H^r(G, A(k^s))$.

Assume that $k$ is perfect. Then:

1. the functor $A \mapsto A(k^s) \colon \mathrm{Gp}_k \to \mathrm{Mod}_G$ is exact; it sends an $r$-fold exact sequence in
   $\mathrm{Gp}_k$ to an $r$-fold exact sequence of discrete $G$-modules, and so defines a canonical map
   $\operatorname{Ext}^r_k(A, B) \to \operatorname{Ext}^r_G(A(k^s), B(k^s))$;
2. for all objects $A$ and $B$ of $\mathrm{Gp}_k$ there is a canonical pairing

    $$\operatorname{Ext}^r_k(A, B) \times H^s(k, A) \to H^{r+s}(k, B),$$

    defined as the map of 1 followed by the
    [Ext pairing](../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/ext-groups-of-discrete-modules.md)
    $\operatorname{Ext}^r_G(A(k^s), B(k^s)) \times H^s(G, A(k^s)) \to H^{r+s}(G, B(k^s))$.

## Depends on

- [Ext groups of discrete modules over a profinite group and the Ext pairing](../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/ext-groups-of-discrete-modules.md), for $\operatorname{Ext}^r_G$ and the Ext pairing
- [Cohomology of a profinite group with discrete coefficients](../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for $H^r(G, -)$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0, "Extensions of algebraic groups", p. 11 ("The category of algebraic group schemes over $k$ is an abelian
  category $\mathrm{Gp}_k$ (recall that all group schemes are assumed to be commutative), and therefore it is possible to
  define $\operatorname{Ext}^r_k(A, B)$ for objects $A$ and $B$ of $\mathrm{Gp}_k$ to be the set of equivalence classes of $r$-fold
  extensions of $A$ by $B$ (see Mitchell 1965, VII)"; "For any object $A$ of $\mathrm{Gp}_k$, $A(k^s)$ is a discrete $G$-module,
  and we often write $H^r(k, A)$ for $H^r(G, A(k^s))$"); Proposition 0.16, p. 11 ("Assume that $k$ is perfect. (a) The
  functor $A \mapsto A(k^s) \colon \mathrm{Gp}_k \to \mathrm{Mod}_G$ is exact. (b) For all objects $A$ and $B$ in $\mathrm{Gp}_k$,
  there exists a canonical pairing $\operatorname{Ext}^r_k(A, B) \times H^s(k, A) \to H^{r+s}(k, B)$"), and its proof, p. 12,
  which defines the canonical map $\operatorname{Ext}^r_k(A, B) \to \operatorname{Ext}^r_G(A(k^s), B(k^s))$ and the pairing
  through it; Notations and Conventions, p. viii ("All algebraic groups and group schemes will be commutative (unless
  stated otherwise)"). Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history ends "01.07.2006. Minor corrections;
  reformatted for reprinting."; the BookSurge paperback was not read.
