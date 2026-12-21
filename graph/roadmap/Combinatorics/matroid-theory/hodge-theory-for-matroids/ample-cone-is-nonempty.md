# The ample cone of the Bergman fan of a matroid is nonempty

Let $M$ be a loopless matroid of rank $r + 1$ on the ground set $E = \{0, 1, \dots, n\}$. The
[ample cone](nef-and-ample-classes.md) $K_M \subseteq A^1(M)_\mathbb{R}$ of its
[Bergman fan](bergman-fan.md) $\Sigma_M$ is nonempty: some piecewise linear function on $\Sigma_M$
is strictly convex.

## Expansion

1. Choose a polytope whose normal fan contains $\Sigma_M$ as a subfan. Verify the ambient space and the fan hypotheses for the restriction map.
2. Fix the convention for normal cones and prove that the corresponding support function represents an ample class on the normal fan. Check the vanishing and positivity conditions at each cone.
3. Apply restriction to that class and identify the resulting class with an element of $K_M$. For the alternative construction from a strictly submodular function, verify the local positivity test for its piecewise linear representative.

## Depends on

- [Nef and ample classes in the Chow ring of a matroid](nef-and-ample-classes.md), for the ample
  cone $K_M$
- [Bergman fan of a matroid](bergman-fan.md), for the fan $\Sigma_M$

## Proof depends on

- [Bergman fan of a matroid](bergman-fan.md), for the embedding as a subfan of a normal fan
- [Restriction of ample classes to a subfan](restriction-of-ample-classes-to-a-subfan.md), for the map on ample classes
- [Strictly submodular function](is-strictly-submodular.md), for the alternative construction

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018), 381–452, §4.2, Proposition 4.4 and the paragraph following it (not read; unverified).
- T. Oda, *Convex Bodies and Algebraic Geometry: An Introduction to the Theory of Toric Varieties*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 15, Springer, 1988, Corollary A.19 (not read; unverified).
