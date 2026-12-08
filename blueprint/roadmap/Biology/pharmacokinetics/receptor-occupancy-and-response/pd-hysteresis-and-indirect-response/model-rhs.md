# Model RHS

Right-hand side of the response ODE for model `m` at drug concentration `Ct` and response `R`,
with $I = \mathrm{inhibFactor}(I_{\max}, IC_{50}, \gamma, C_t)$ and
$S = \mathrm{stimFactor}(S_{\max}, SC_{50}, \gamma, C_t)$: $k_{in} I - k_{out} R$ for Model I
(inhibition of production), $k_{in} - k_{out} I R$ for Model II (inhibition of loss),
$k_{in} S - k_{out} R$ for Model III (stimulation of production) and $k_{in} - k_{out} S R$ for
Model IV (stimulation of loss).
