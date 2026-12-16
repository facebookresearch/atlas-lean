# Clause Score

The signed-pair clause score, with the reference indexed by `none` and `s = polarity`:
`(1 + s b * Y none x) / 2` for a unary clause `[(x, b)]`;
`(1 + s b * Y none x) / 4 + (1 + s c * Y none z) / 4 + (1 - s b * s c * Y x z) / 4` for a
binary clause `[(x, b), (z, c)]`; and `0` for an empty clause or one longer than two.
