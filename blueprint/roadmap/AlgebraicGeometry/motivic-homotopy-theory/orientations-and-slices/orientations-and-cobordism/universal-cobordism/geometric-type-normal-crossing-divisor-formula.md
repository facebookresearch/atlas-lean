# The geometric-type SNC divisor formula

In every geometric-type functor A_*, for smooth transverse divisors E1,E2 and smooth F∼E1+E2 on smooth Y, $[F]=[E1]+[E2]+i_{D*}F_A^{11}(c1(O_D(E1)),c1(O_D(E2)))1_D$, with D=E1∩E2. If the two normal lines are inverse, that correction is −[P_D(O⊕O_D(E1))].

## Proof sketch

Expand $F_A(u,v)=u+v+uvF_A^{11}$; the section and Chern projection formulas turn the mixed term into the pushforward from D. For the inverse-normal-line case take X=P_D(O⊕L) with the section P_D(L), whose normal line is L. Deform that Cartier section to its normal cone by blowing up Z×0 in X×P¹. Blowing up the Cartier divisor Z in X is an isomorphism. The other special component is P_D(O⊕L^∨), isomorphic to X by tensoring with L. The regular fiber is X, and the two special components meet along D with inverse normal lines. Apply the first identity on the smooth deformation and push to D. Its left side is $[X]-[X]-[X]=-[X]$, giving the correction. This calculation uses the geometric-type axioms and the explicit Cartier deformation, without projective-bundle or affine-bundle invariance assumptions.

## Depends on

- [Geometric-type oriented Borel–Moore functors](oriented-borel-moore-functor-geometric-type.md)

## Proof depends on

- [The blow-up of a coherent ideal](../../../../birational-geometry/blow-ups-and-modifications/blow-up-of-a-coherent-ideal.md)

## Sources

- Levine–Pandharipande, “Algebraic cobordism revisited,” [*Inventiones mathematicae* 176 (2009), 63–130](https://doi.org/10.1007/s00222-008-0160-8). In the [journal-form author copy](https://people.math.ethz.ch/~rahul/acrj.pdf), § 3.3, pp. 19–21, especially Lemmas 3.2–3.3 and Corollary 3.4, for the two-component formula and the inverse-normal-line correction in algebraic cobordism. The proof above applies the same mixed-term expansion and Cartier deformation in any geometric-type functor.
- Levine–Morel, Algebraic Cobordism, Springer Monographs in Mathematics (2007) — [source edition](https://doi.org/10.1007/3-540-36824-8), § 2.5.2, diagram (2.4), pp. 41–42, for the deformation; Propositions 2.5.1–2.5.2, pp. 42–43, for related blow-up identities in geometric type. Example 3.1.6, p. 53, and Proposition 3.1.9, pp. 54–55, give the divisor formula in algebraic cobordism.
