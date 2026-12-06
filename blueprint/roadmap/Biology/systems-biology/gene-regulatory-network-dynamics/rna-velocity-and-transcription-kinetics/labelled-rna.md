# Labelled RNA

Labelled (new) RNA at time `t` of a labelling pulse: `ρα/γ · (1 - e^{-γt})`,
with synthesis rate `α`, degradation rate `γ` and labelling efficiency `ρ`.
Qiu et al. (2022, STAR Methods, Model 2) give this as the labelled-RNA solution of
$l' = \rho\alpha - \gamma l$, $l(0) = 0$, with synthesis rate $\alpha$, degradation rate $\gamma$
and labelling correction coefficient $\rho$. The formula is taken here for all real parameters;
when $\gamma = 0$, division by zero is read as $0$, so the value is $0$ (not the limit
$\rho\alpha t$).
