# Single-pass capillary transit with plasma protein binding

A solute passes once through a
capillary of length `L` with plasma flow `F` and permeability–surface area product `PS`, bound in
plasma to a protein at concentration `A` with `n` binding sites of dissociation constant `KD` per
molecule. A transit is a pair of concentration profiles along the capillary, the free solute
`free x` and the protein-bound solute `bound x` at position `x`, such that:

* binding is in rapid equilibrium with the protein in excess over the solute, so that the
  unoccupied sites are taken to be all `n A` sites: `KD · bound x = n A · free x` for
  `x ∈ [0, L]`;
* in plug flow only free solute crosses the capillary wall, with no back-flux during the single
  pass: the total concentration `free + bound` is continuous on `[0, L]` and has derivative
  `-(PS / L) · free x / F` at every `x ∈ (0, L)`, which for `F ≠ 0` is the mass balance
  `F (free + bound)' = -(PS / L) · free`.

## Sources

- W. M. Pardridge, Pharmaceutics 14 (2022) 1283, Section 11.2 and Equation (4), for the binding parameters, the free fraction available for transport and the unoccupied protein concentration approximated by the total one; the source does not write out the plug-flow mass balance.
