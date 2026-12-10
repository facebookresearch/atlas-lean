# Instantaneous feedback control

`u(a, a_*, t) = s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)`,
where `ψ` is the perception function of the infected total `I` and `κ` the rescaled penalty:
the control is proportional to the product of the susceptible density at `a` and the infected
density at `a_*`.

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13).
