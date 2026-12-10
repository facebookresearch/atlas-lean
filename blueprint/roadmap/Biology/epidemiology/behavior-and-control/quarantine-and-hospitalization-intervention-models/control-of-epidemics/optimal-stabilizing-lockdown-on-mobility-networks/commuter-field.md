# Network SIS field from commuting

With transmission rate `β`, recovery rate `γ`, time
fractions `τ` and populations `N`, location `i` has infected fraction `x i`; its susceptible
residents `(1 - x_i) τ_il` present at location `l` are infected at rate `β` times the prevalence
`∑_j N_j τ_jl x_j / ∑_k N_k τ_kl` among those present at `l`, and infected residents recover at rate
`γ`: `F_i(x) = ∑_l (1 - x_i) τ_il (∑_j N_j τ_jl x_j / ∑_k N_k τ_kl) β - γ x_i`. A location `l` with
`∑_k N_k τ_kl = 0` contributes `0` (division by zero is `0`).

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.2, Eq. (4.2).
