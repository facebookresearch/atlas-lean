# Averaged Coefficients

Averaging over primary-only and coinfected hosts at the fast equilibrium. With
$\nu = \nu^*$ = `fastFraction`, the coefficients are $\bar a = (1 - \nu) a_U + \nu a_V$,
$\bar c_{SI} = (1 - \nu) c_{SU} + \nu c_{SV}$, $\bar c_{IS} = (1 - \nu) c_{US} + \nu c_{VS}$,
$\bar c_{II} = (1 - \nu)^2 c_{UU} + (1 - \nu) \nu (c_{UV} + c_{VU}) + \nu^2 c_{VV}$,
$\bar\beta = (1 - \nu) \beta_U + \nu \beta_V$, $\bar\gamma = (1 - \nu) \gamma$ and
$\bar\mu = (1 - \nu) \mu_U + \nu \mu_V$, where $c_{XY}$ is the entry of $c$ at the indices of $X$
and $Y$ (`0`, `1`, `2` for `S`, `U`, `V`).
