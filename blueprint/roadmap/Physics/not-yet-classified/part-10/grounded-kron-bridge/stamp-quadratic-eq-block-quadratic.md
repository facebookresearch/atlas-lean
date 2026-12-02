# Totalized stamp identity for the dissipation

For any resistance values, the stamped
quadratic form `Σ_{e ∈ Rset} (φ(tail e) - φ(head e))² / R e` of a grounded potential is the block
quadratic form of the relabelled grounded conductance matrix. Division is Lean's, so a branch
with resistance value `0` contributes `0`, as an open branch would, while a physical short would
force equal endpoint potentials; the sum is the resistor dissipation only when every resistance
in `Rset` is positive, as in `groundedKron_correct`.
