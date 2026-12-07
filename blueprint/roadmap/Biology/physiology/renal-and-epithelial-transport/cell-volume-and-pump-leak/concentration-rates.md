# Concentration Rates

The right-hand sides of the sodium, potassium and chloride equations, with dilution by a
prescribed cell volume (equations (1)–(6) of Düsterwald et al., eLife 7, e39575 (2018)). The
arguments are the bath concentrations `Na_o`, `K_o`, `Cl_o`, the specific membrane capacitance
`C_m`, the constants `F`, `R`, `T`, the pump-rate constant `P`, the leak conductances `gNa`,
`gK`, `gCl`, the KCC2 conductance `gKCC2`, the mean impermeant charge `z`, the prescribed volume
`w`, area-to-volume ratio `A_m` and impermeant-anion concentration `X_i`, the time `t` and the
intracellular concentrations `Na`, `K`, `Cl`. With the Nernst potentials `E_Na`, `E_K` of
valence `1` and `E_Cl` of valence `-1` (`nernstPotential`),
`V_m = F (Na + K - Cl + z X_i(t)) / (C_m A_m(t))`, the pump rate `J_p = P (Na / Na_o)³`, the
KCC2 flux `J_KCC2 = gKCC2 (E_K - E_Cl)` and the dilution factor `w'(t) / w(t)`, the three
components are
`-(A_m(t) / F) (gNa (V_m - E_Na) + 3 J_p) - (w'(t) / w(t)) Na`,
`-(A_m(t) / F) (gK (V_m - E_K) - 2 J_p - J_KCC2) - (w'(t) / w(t)) K` and
`(A_m(t) / F) (gCl (V_m - E_Cl) + J_KCC2) - (w'(t) / w(t)) Cl`.
Here `w'(t)` is `deriv w t`, which is `0` where `w` is not differentiable, a quotient by `0` is `0`,
and the logarithm in the Nernst potentials is `log |u|` with `log 0 = 0`.
