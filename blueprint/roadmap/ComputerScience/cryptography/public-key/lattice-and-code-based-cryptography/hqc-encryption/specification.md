# Specification

An HQC-PKE specification over a cyclic model, parameters with weights `w`, `w_r`, `w_e`, and a
public code with generator matrix `G` and decoder: a scheme whose key generation draws `h`
uniformly and `x, y` uniformly of weight `w`, and outputs the public key `(h, s)` with
`s = x + h y` and the secret key `y`; whose encryption of `m` under `(h, s)` draws `r₁, r₂`
uniformly of weight `w_r` and `e` uniformly of weight `w_e`, and outputs `u = r₁ + h r₂` and
`v = trunc(m G + s r₂ + e)`, where `m G` is padded with zeros to length `n` and `trunc` keeps the
first `n₁ n₂` coordinates; and whose decryption of `(u, v)` with `y` applies the decoder to
`v - trunc(u y)`. It also records, for all `h, x, y, r₁, r₂, e, m`, with `s = x + h y` and
`(u, v)` as above, the received-word identity `v - trunc(u y) = m G + trunc(x r₂ - r₁ y + e)`,
and, when `x, y` have weight `w`, `r₁, r₂` weight `w_r` and `e` weight `w_e`, the syndrome
parities `parity(s) = w (1 + parity(h))`, `parity(r₁ + h r₂) = w_r (1 + parity(h))` and
`parity(s r₂ + e) = parity(s) w_r + w_e` (mod 2).
