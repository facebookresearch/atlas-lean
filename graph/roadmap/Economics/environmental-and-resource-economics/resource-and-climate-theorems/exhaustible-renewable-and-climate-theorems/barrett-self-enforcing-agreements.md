# Barrett self-enforcing international environmental agreements

In the linear-quadratic abatement game, coalitions that are internally and externally stable achieve much only where cooperation itself gains little, so self-enforcing agreements deliver little exactly when the gains from cooperation are large.

**Setting.** There are $N\ge3$ identical countries choosing abatement $q_i\ge0$, with $Q=\sum_iq_i$. Country $i$ earns

$$
\pi_i=\frac{b}{N}\left(aQ-\frac{Q^{2}}{2}\right)-\frac{c}{2}q_i^{2},\qquad a,b,c>0,\quad \gamma=\frac{c}{b}.
$$

A coalition of $k$ signatories chooses abatement to maximize members' joint payoff as a Stackelberg leader; non-signatories best respond individually. Size $k$ is stable if no signatory gains by leaving (internal stability) and no non-signatory gains by joining (external stability). Noncooperative and fully cooperative abatement are $Q_0=a/(1+\gamma)$ and $Q_c=aN/(N+\gamma)$.

**Theorem (Barrett 1994).** A stable coalition size $k^*\in\{2,\dots,N\}$ exists. For each coalition size $k$, put $m=N-k$, $d=N\gamma+m$, $D=d^2+k^2N\gamma$. Signatories choose $x_k=akN\gamma/D$ and each non-signatory chooses $y_k=ad/D$. If $Q_k=kx_k+my_k$, their aggregate welfare is $W_k=b(aQ_k-Q_k^2/2)-c(kx_k^2+my_k^2)/2$. When $W_N>W_0$, the fraction of the gains closed by a stable coalition is $(W_{k^*}-W_0)/(W_N-W_0)$; any bound on this fraction must specify the parameter region.

## Expansion

- Solve the non-signatories' best responses and the coalition's leadership problem in closed form, accounting for the nonnegativity constraint.
- Write coalition and fringe payoffs as functions of $k$ and characterize internal and external stability as sign conditions on payoff differences.
- Show existence of a stable size by a discrete intermediate value argument on these differences.
- Compare the payoff at $k^*$ with full cooperation as $\gamma$ varies, showing large $k^*$ only where $Q_c/Q_0$ is near one.

## Depends on

- [Economy of polluting firms with abatement costs](emission-abatement-cost-economy.md)

## Proof depends on

None.

## Sources

- [Barrett (1994), Self-Enforcing International Environmental Agreements, Oxford Economic Papers 46, 878-894](https://doi.org/10.1093/oep/46.supplement_1.878)
