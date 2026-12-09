# Adjusted Quality

Quality after the variant-base policy with threshold `T` (default `20`, that is Q20): a
variant base (`variant = true`) with quality `Q < T` is discarded (`none`), a variant base with
`T ≤ Q` receives quality `T`, and a reference base keeps its quality `Q`.
