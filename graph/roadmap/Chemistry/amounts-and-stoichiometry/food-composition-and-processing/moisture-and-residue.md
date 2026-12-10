# Apparent moisture and residue of a weighed food portion

For an initial net food
portion mass `m > 0` and an analytically dried net residue `0 ≤ r ≤ m`, apparent wet-basis
moisture is `(m - r) / m`, and the complementary residue fraction is `r / m`. Multiplying
either fraction by `100` gives its percentage. Net masses subtract the empty-container tare
from the gross weighings, in the same unit. Zero residue and zero mass loss are permitted.

The refinement uses an explicit additive mass balance. `mw` and `ms` are the original
water and non-water masses; `retained`, `entered`, `escaped`, and `regained` are water
remaining after drying, incoming material, outgoing non-water material, and water regained
before weighing. `formed` and `consumed` are water formed or consumed by reaction, with
opposite changes to the non-water matrix; `matrixChange` is any other signed change to
that matrix. Both weighings subtract the original tare, so `tareChange` is its signed drift.
These balance equations are modeling hypotheses, not conclusions supplied by the balance.

When all initial water is removed, no material enters, no non-water material leaves,
the matrix is unchanged, no water is formed or consumed, the tare is unchanged, and
no water is regained, the mass loss is the original water mass and the residue is the
original dry-solids mass. Under these conditions the apparent fraction identifies
the original wet-basis water content. The error formula also records that retained water
counts as residue, while escaped non-water material and reaction-formed water that is lost
count as apparent moisture; complementarity holds regardless of these errors.
The statement concerns only the weighed portion.

## Sources

- D. J. McClements, Determination of Moisture and Total Solids, §§3.4.1 and 3.4.3, https://people.umass.edu/~mcclemen/581Moisture.html (drying measurements and qualitative error mechanisms only). The additive balance is a modeling assumption of this statement, not a formula from McClements.
