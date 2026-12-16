# Field of definition of the endomorphisms of a product of isogenous abelian varieties

Let $k$ be a number field, $A$ an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over $k$
and $A'$ an abelian variety over $k$ that is isogenous to $A$ over some extension of $k$. Let $k_1$
be the smallest extension of $k$, inside a fixed algebraic closure $\bar k$, over which all
endomorphisms of $A \times A'$ are defined. Then $k_1$ is a finite Galois extension of $k$, it is
contained in the field generated over $k$ by the coordinates of the $3$-torsion points of $A \times
A'$, and

$$[k_1 : k] \le 4 (9g)^{4g}.$$

This is the form in which Gaudron and Rémond use a theorem of Silverberg on fields of definition of
homomorphisms of abelian varieties, at the start of the proofs of their isogeny estimate
(*Polarisations et isogénies*, §9, p. 2097); they note that $k_1$ is Galois over $k$ by its
definition (p. 2099). The bound enters through the factor $4(9g)^{4g}$ of the constant $P$ of the
[bounds for the last minima](last-minimum-bounds.md).

## Expansion

This node is still to be broken down. A good expansion states and links:

- Silverberg's theorem with its exact hypotheses and locator, read in her paper, which could not be
  read here;
- the derivation from it of the form above: the inclusion of $k_1$ in the field of the $3$-torsion
  points and the bound for $[k_1 : k]$;
- the Galois property of $k_1$, which follows from its minimality.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Isogenies of abelian schemes](../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), for isogenies and $3$-torsion
  points

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: §9, p. 2097 (the field $k_1$, the bound
  $[k_1 : k] \le 4(9g)^{4g}$ after Silverberg and the inclusion in the field of the $3$-torsion), and
  the proof of Lemme 9.2, p. 2099 ($k_1$ is Galois over $k$).
- A. Silverberg, *Fields of definition for homomorphisms of abelian varieties*, J. Pure Appl. Algebra
  77 (1992), 253–262, <https://doi.org/10.1016/0022-4049(92)90141-2>, as cited by Gaudron and Rémond,
  p. 2097 (not read).
