# Drift of the SEIQR model with general incidence

Write the state as $(S,E,I,Q,R)$
for susceptible, exposed, infectious, quarantined and recovered populations. The real parameters
are recruitment $b$, transmission $β$, natural and disease mortality $μ,ν$, vaccination $η$,
progression $λ$, recovery $γ$, release $τ$ and quarantine rates $d_1,d_2,d_3$ for $I,E,S$.
For a real function $h$, put $f=β S h(\max(I,0))$. The five components are
$b-f-(η+μ+d_3)S$, $f-(λ+μ+d_2)E$, $λE-(μ+ν+γ+d_1)I$,
$d_3 S+d_2 E+d_1 I-(μ+τ)Q$ and $ηS+τQ+γI-μR$.
Here $λ$ is `progression` and $ν$ is `ε` in the shared rate record. The convex incidence
term is switched off, so the record's $δ$ plays no role. The extension to negative $I$
uses only the value of $h$ at zero.

## Sources

- [B. Boukanjime and M. Maama, *Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise* (arXiv:2412.00405, 2024, Section 2)](<https://arxiv.org/abs/2412.00405>) (not read; unverified).
