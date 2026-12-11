# Field

The two-variant SIRS vector field, with one shared immune class and no co-infection: in
the notation of `Params`, at the state $(S, I_1, I_2, R)$ it is
$S' = \Lambda - \beta_1 S I_1 - \beta_2 S I_2 - d_S S + \delta R$,
$I_i' = \beta_i S I_i - (\gamma_i + \rho_i + d_{I_i}) I_i$ for $i = 1, 2$, and
$R' = (\gamma_1 + \rho_1) I_1 + (\gamma_2 + \rho_2) I_2 - (d_R + \delta) R$.
