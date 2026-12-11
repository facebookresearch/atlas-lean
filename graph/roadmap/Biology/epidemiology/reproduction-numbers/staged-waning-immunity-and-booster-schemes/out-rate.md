# Disease-free outflow rate of a susceptible stage

`outRate n P i = boost P i + wane P i + μ`
for `i < n`, and `outRate n P i = boost P i + μ` for `i ≥ n`: the last stage `S_n` does not wane.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eq. (3.3): `outRate n P i` is `-d_i(0)` when `p_0 = 0`, as `d_0(0) = -(δ + μ)` there.
