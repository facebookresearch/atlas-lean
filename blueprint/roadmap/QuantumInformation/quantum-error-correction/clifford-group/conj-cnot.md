# Conjugation by `CNOT_{c,t}` in binary coordinates

`⟨k, x, z⟩ ↦ ⟨k, x', z'⟩`, where `x'`
is `x` with `x_t` replaced by `x_t + x_c` and `z'` is `z` with `z_c` replaced by `z_c + z_t`: bit
flips spread from control to target, phase flips from target to control, and the phase is
unchanged. This is conjugation by CNOT only for `c ≠ t` (`toMatrix_conjCnot`); for `c = t` it
clears `x_t` and `z_c`.
