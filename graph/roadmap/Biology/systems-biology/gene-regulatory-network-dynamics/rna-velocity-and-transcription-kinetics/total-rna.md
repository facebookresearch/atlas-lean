# Total RNA

Total RNA at time `t`: `r₀ e^{-γt} + α/γ · (1 - e^{-γt})`, with initial
amount `r₀`.
Qiu et al. (2022, STAR Methods, Model 2) give this as the total-RNA solution of
$r' = \alpha - \gamma r$, $r(0) = r_0$, with synthesis rate $\alpha$ and degradation rate $\gamma$.
The formula is taken here for all real parameters; when $\gamma = 0$, division by zero is read
as $0$, so the value is $r_0$ (not $r_0 + \alpha t$).
