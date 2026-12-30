# Pro Etale Tilting

The actual induced pro-etale site functor. Its hypothesis `h` is preservation of
pro-etaleness by tilting only for the pro-etale maps into `K`, which is exactly what the object map
uses. The global `PreservesProEtale p` is the special case: a proof `H` of it gives `h` as
`fun T hT ↦ H T.hom hT`.
