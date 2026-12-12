# Explicit Euler step of the susceptibles

From the state `s, i` at time `t` and a
control `u` on `[t, t + h]`, `s(a, t + h) = s(a) - h s(a) ∫_Λ (β(a, a_*) - u(a, a_*)) i(a_*) da_*`.

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (10).
