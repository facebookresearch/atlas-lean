# DReLU on residues modulo `n`

For `a : ZMod n`, `drelu a` is true exactly when the lift
`a.val` is less than `(n + 1) / 2`, which is `⌈n / 2⌉`: CrypTFlow2's condition for `a` to count as
nonnegative in `ℤ_n`. Here `ZMod.val` is Mathlib's lift to `ℕ`, the representative in
`0, …, n - 1` for `n > 0` and the absolute value on `ZMod 0 = ℤ`.

## Sources

- Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020, [arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), §3.3.
