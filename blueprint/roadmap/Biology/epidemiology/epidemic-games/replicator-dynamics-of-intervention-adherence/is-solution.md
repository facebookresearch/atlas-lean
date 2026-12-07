# Solutions of the coupled SIRS–replicator adherence model

`IsSolution β γ μ δ p ξ c q ν S I x` says that the susceptible fraction `S`, the infected fraction
`I` and the adherence share `x` (with `R = 1 - S - I` the recovered and vaccinated fraction) have,
at every time `t ≥ 0`, the two-sided derivatives

`S' = μ (1 - q) - b(x) β S I - (μ + ν) S + δ (1 - S - I)`,
  `I' = b(x) β S I - (γ + μ) I`,
  `x' = x (1 - x) (π_A - π_N)`,

where `b(x) = p x + (1 - x)` (`transmissionFactor`), `π_N = -β I ξ (1 - x) - p β I ξ x`
(`payoffNonadherent`) and `π_A = p π_N - c` (`payoffAdherent`). Here `β` is the transmission rate,
`γ` the recovery rate, `μ` the birth and death rate, `δ` the rate of waning immunity, `p` the
relative transmission rate of an adherer (whose transmission rate is `p β`; in the payoffs, each
adhering party in an encounter multiplies the risk by `p`), `ξ` the perceived risk of infection
and `c` the cost of adherence; a fraction `q` of births is vaccinated and susceptibles are
vaccinated at rate `ν`, and `q = ν = 0` is the model without vaccination. The parameters are
arbitrary real numbers, and no initial condition or range of values is imposed.

## Sources

- C. M. Saad-Roy and A. Traulsen, Proc. Natl. Acad. Sci. USA 120 (2023) e2311584120, Model Framework (eqs. 1, 2 and 3a–3c, with the payoffs) and Materials and Methods B (eqs. 7–10, with `R = 1 - S - I`).
