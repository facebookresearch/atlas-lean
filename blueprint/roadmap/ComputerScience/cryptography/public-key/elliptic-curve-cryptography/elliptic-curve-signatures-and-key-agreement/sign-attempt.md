# Sign Attempt

A signing attempt with a supplied nonce. Given a nonce `k`, let `R = [k]G`. The attempt
fails (`none`) if `R` is the point at infinity; otherwise `r = convert(x_R) mod n` and
`s = k⁻¹(e(m) + r·d) mod n`, and it fails if `r = 0` or `s = 0` and returns `(r, s)`
otherwise.
