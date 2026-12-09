# Alc Frame

An `R`-frame for ALC concepts over a finite set `R` of role names (represented as a finite
type): a nonempty domain `Domain` with a binary relation `rel r` for each role `r : R`.
`ALC^R` consists of the `Cslib.Logic.Modal.ALC.Concept`s over `R`; every such concept
automatically has its role names in `R`.
