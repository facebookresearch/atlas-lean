# Activation Factor

Activator prefactor of convenience kinetics, for an activator at concentration `d`
with activation constant `K`: `d / (K + d)` when `alternative = false` (the saturating
form) and `1 + d / K` when `alternative = true` (the alternative form). Lean's
`x / 0 = 0` convention gives `d / (K + d) = 0` when `K + d = 0`.

## Sources

- W. Liebermeister and E. Klipp, "Bringing metabolic networks to life: convenience rate law and thermodynamic constraints", Theoretical Biology and Medical Modelling 3 (2006), 41, Results, "The convenience kinetics", Eq. (4), https://doi.org/10.1186/1742-4682-3-41.
