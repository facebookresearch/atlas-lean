# Right-hand side of an indirect-response model

Right-hand side of the response ODE for model `m` at drug concentration $C_t$ and response $R$, for
zero-order production rate $k_{in}$, first-order loss rate $k_{out}$, maximal fractional inhibition
$I_{\max}$ and stimulation $S_{\max}$, potencies $IC_{50}$ and $SC_{50}$ and Hill exponent $\gamma$,
with $I = \mathrm{inhibFactor}(I_{\max}, IC_{50}, \gamma, C_t)$ and
$S = \mathrm{stimFactor}(S_{\max}, SC_{50}, \gamma, C_t)$: $k_{in} I - k_{out} R$ for Model I
(inhibition of production), $k_{in} - k_{out} I R$ for Model II (inhibition of loss),
$k_{in} S - k_{out} R$ for Model III (stimulation of production) and $k_{in} - k_{out} S R$ for
Model IV (stimulation of loss).
