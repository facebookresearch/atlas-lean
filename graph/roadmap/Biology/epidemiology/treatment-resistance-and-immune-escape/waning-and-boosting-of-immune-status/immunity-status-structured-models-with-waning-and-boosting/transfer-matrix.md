# Transfer Matrix

Removal and aging matrix of the infected equations, with aging rates `τ`, death rates `μ` and
recovery rates `γ`, indexed by pairs $(j, k)$ of an infected immunity class `j` and an age group
`k`: its diagonal entry at $(j, k)$ is $\tau_k + \mu_k + \gamma_{jk}$, its entry in row $(j, k + 1)$
and column $(j, k)$ is $-\tau_k$, and every other entry is zero.
