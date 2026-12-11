# Absolute-risk integral under proportional hazards with competing mortality

For coefficients `β` and a fixed vector `Z` of `K` risk factors, put $I(u)=I_0(u)\exp(\beta\cdot Z)$
and let `m u Z` be the other-cause mortality hazard. The risk from age `a` over horizon `s`,
conditional on being alive and disease-free at `a`, is
$\int_a^{a+s} I(u)\exp(-\int_a^u (I(v)+m(v,Z))\,dv)\,du$. Age `a` and horizon `s` use the same time
unit, and hazards are rates per that unit. The probability interpretation uses `a ≥ 0`, `s ≥ 0` and
nonnegative, interval-integrable hazards on the horizon. The definition itself uses oriented
interval integrals with Mathlib's usual Bochner convention (zero on nonintegrable inputs to a
Bochner integral). An empty covariate vector has dot product zero, so the disease hazard is then the
baseline itself.

## Sources

- Chatterjee, Shi and García-Closas (2016), Box 1, absolute risk formula.
