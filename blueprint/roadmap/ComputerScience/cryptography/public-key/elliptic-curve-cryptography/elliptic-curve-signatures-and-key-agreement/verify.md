# Verify

Core verification. It rejects `none` and any `(r, s)` with `r` or `s` outside
`[1, n - 1]`; otherwise it sets `u = e(m)·s⁻¹ mod n`, `v = r·s⁻¹ mod n` and
`R₁ = [u]G + [v]Q`, rejects if `R₁` is the point at infinity, and accepts exactly when
`r = convert(x_R₁) mod n`.
