# Reconstructed Network

One reconstructed reaction for each nonzero `(parameter, monomial)` coefficient vector.
Products are totalized with `Int.toNat`; the wanted result requires nonnegativity before
asserting that this network realizes the ODE.
