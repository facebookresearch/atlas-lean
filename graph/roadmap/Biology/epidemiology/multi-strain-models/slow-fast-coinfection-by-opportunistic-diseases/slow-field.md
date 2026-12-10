# Slow Field

The demographic and primary-infection terms in compartment order `(S, U, V)`. At
$x = (S, U, V)$ its components are
$rS + a_U r U + a_V r V - mS - (c_{SS} S + c_{SU} U + c_{SV} V) S - \beta_U S U - \beta_V S V +
\gamma U$, $-mU - (c_{US} S + c_{UU} U + c_{UV} V) U + \beta_U S U + \beta_V S V - \gamma U -
\mu_U U$ and $-mV - (c_{VS} S + c_{VU} U + c_{VV} V) V - \mu_V V$, where
$c_{XY}$ is the entry of $c$ at the indices of $X$ and $Y$ (`0`, `1`, `2` for `S`, `U`, `V`).
