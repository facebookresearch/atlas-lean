# Vector Field

The diagnostic-test SIR vector field, in coordinate order $(S, Q_S, I, Q_I, R, Q_R)$. With
$M = N - Q_S - Q_I - Q_R$, its components are
$S' = -\beta S I / M + \alpha R + \phi (1 - \tau_B) Q_S - \rho (1 - \tau_A) S$,
$Q_S' = \rho (1 - \tau_A) S - \phi (1 - \tau_B) Q_S$,
$I' = \beta S I / M - \rho \sigma_A I - \gamma I$,
$Q_I' = \rho \sigma_A I - \gamma Q_I$,
$R' = \gamma (I + Q_I) - \rho (1 - \tau_A) R + \phi \sigma_B Q_R - \alpha R$ and
$Q_R' = \rho (1 - \tau_A) R - \phi \sigma_B Q_R$.
Transmission is defined on the domain $M > 0$.
