# Signed division of a residue modulo a positive `n` by an integer

For `x : ZMod n` and `d : ℤ`, `rdiv x d` is the floor quotient `Int.fdiv (Int.bmod x.val n) d`,
cast to `ZMod n`, where `Int.fdiv` rounds the quotient toward `-∞` (it is `0` when `d = 0`). For
`n ≠ 0` this is signed division: `x.val ∈ {0, …, n - 1}` is the unsigned lift of `x`, and the
balanced residue `Int.bmod x.val n` is its signed lift, `x.val - n` if `x.val ≥ n'` and `x.val`
otherwise, for the threshold `n' = ⌈n / 2⌉`, computed as `(n + 1) / 2` in `ℕ`. For `n = 0` it is
not: `ZMod 0 = ℤ`, `x.val` is `x.natAbs` and `Int.bmod x.natAbs 0 = x.natAbs`, so `rdiv x d` is the
floor quotient of `|x|` by `d`, not signed floor division of `x`.

## Sources

- Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, [Equation (2)](https://arxiv.org/abs/2010.06457v1).
