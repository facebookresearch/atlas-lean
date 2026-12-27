# Etale Tilting

The actual induced etale site functor. Its hypothesis `h` is preservation of etaleness by
tilting only for the etale maps into `K`, which is exactly what the object map uses. The global
`PreservesEtale p` is the special case: a proof `H` of it gives `h` as `fun T hT ↦ H T.hom hT`.
