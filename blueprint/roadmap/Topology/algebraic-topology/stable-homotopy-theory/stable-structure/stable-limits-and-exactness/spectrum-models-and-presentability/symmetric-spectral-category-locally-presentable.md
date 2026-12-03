# Local presentability of simplicial symmetric spectra

The ordinary category of symmetric spectra of pointed simplicial sets in U is locally finitely presentable.

## Proof sketch

Its sorts are the simplices in each spectrum level. Faces, degeneracies, finite permutation actions and bonding maps indexed by the simplices of S¹ are unary operations, with basepoint constants and finite-term equations. Encode these unary operations and equations by a U-small ordinary category A with a zero object 0. The models are functors A→Set taking 0 to a singleton. Functor diagrams admit a reflective quotient L(F)(a)=F(a)⊔_(F(0))*; its structure maps are induced by those of F, and L(F)(0)=*. This reflector and the inclusion preserve filtered colimits. A diagram is a filtered colimit of diagrams with finitely many generators and relations: finite lists of its elements and the finitely many relations witnessed among them form the filtering category. Those finitely presented diagrams are compact. Their reflected diagrams are compact in the model category by adjunction, form an essentially U-small class, and generate every model under filtered colimits. All other colimits are obtained by reflection. This proves local finite presentability of this particular unary theory, without appealing to an unverified general algebra-category theorem.

## Depends on

- [Symmetric Spectrum](../../../../../not-yet-classified/symmetric-spectrum.md)

## Sources

- Hovey–Shipley–Smith, Symmetric spectra, JAMS 13 (2000), 149–208 — [source edition](https://doi.org/10.1090/S0894-0347-99-00320-3), Definitions1.2.1/1.2.2 and Proposition1.2.10, simplicial symmetric-spectrum operations; §2.2, sphere-module presentation. The finite unary presentation and reflected finite-generator proof are the explicit derived argument here.
