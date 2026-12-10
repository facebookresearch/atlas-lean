# Entropy lower bound for `C(4m, m)`

For every natural number `m`,
`(256 / 27) ^ m ≤ (4m + 1) C(4m, m)`. Here `256 / 27 = 2 ^ {4 h(1/4)}`, where `h` is the binary
entropy in bits, and the bound is `MathlibExt.InformationTheory.HammingBallVolume.choose_mul_pow_ge`
for `q = 2`, `n = 4m` and `x = m / n = 1/4`.
