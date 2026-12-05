# A homotopy-universal completion

Every pair (Z,z) with Z a connected based CW complex extends to a π_*-universal pair
(K,u) with Z a subcomplex of K and u|_Z=z.

## Proof sketch

Wedge in circles to make π_1 surjective. At stage n attach (n+1)-cells along the kernel
of π_nK_n→h(S^n), extending u_n by the Mayer–Vietoris/exactness axiom, and wedge in
(n+1)-spheres representing all values of h(S^{n+1}). For the union, split its mapping
telescope into odd and even cylinders. The wedge and Mayer–Vietoris axioms glue the
compatible u_n to u. CW connectivity of the cell attachments gives π_*-universality.

## Depends on

- [A Brown homotopy-universal pair](brown-homotopy-universal-pair.md)

## Expansion

- Extract the CW cell-attachment connectivity and mapping-telescope/union comparison used in the source proof; these are required support when this route is made ready.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [checked edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Lemma 4E.3 and complete proof, pp450–451.
