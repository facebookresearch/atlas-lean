# Admissible multiplier

For an elliptic curve `W`, `MulGood W K n` means that
`n • genericPoint W K` is nonzero and is not the base change of any point of `W` over `K`. This is
the condition `mulPull W K n` needs. It fails for `n = 0`; `zsmul_genericPoint_good` shows that it
holds when `K` is algebraically closed and `(n : K) ≠ 0`.
