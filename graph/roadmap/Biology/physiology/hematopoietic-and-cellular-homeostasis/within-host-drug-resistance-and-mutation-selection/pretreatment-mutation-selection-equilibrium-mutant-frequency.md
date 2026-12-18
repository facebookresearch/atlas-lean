# Pre-treatment mutation–selection balance of resistant mutants

Before therapy begins, when a drug-resistant viral mutant carries a replication fitness cost $s$ exceeding the forward mutation rate $\mu$, the two-strain within-host model has a unique positive coexistence equilibrium at which the mutant fraction of infected cells equals $\mu / s$.

**Theorem (Pre-treatment mutation–selection balance).** Consider the untreated ($\varepsilon_w = \varepsilon_m = 0$) [two-strain within-host viral resistance model](two-strain-within-host-viral-resistance-model.md) with $R_{0,w} > R_{0,m} > 0$, fitness cost $s = 1 - R_{0,m} / R_{0,w} \in (0, 1)$, and forward mutation probability $\mu \in (0, s)$ satisfying $(1 - \mu) R_{0,w} > 1$. Then there exists a unique steady state $(T^*, I_w^*, V_w^*, I_m^*, V_m^*)$ with $I_w^* > 0$ and $I_m^* > 0$:

$$T^* = \frac{\lambda}{d_T\,(1 - \mu)\,R_{0,w}}, \qquad \frac{I_m^*}{I_w^*} = \frac{\mu}{s - \mu}, \qquad \frac{I_m^*}{I_w^* + I_m^*} = \frac{\mu}{s}.$$

Moreover, the total infected-cell equilibrium satisfies

$$I_w^* + I_m^* = \frac{\lambda}{d_I}\Bigl(1 - \frac{1}{(1 - \mu) R_{0,w}}\Bigr),$$

so when $k_w = k_m$, the free-virus mutant fraction $V_m^* / (V_w^* + V_m^*)$ also equals $\mu / s$.

**Proof sketch.** Put $r_w = \beta_w k_w / (c d_I)$ and $r_m = \beta_m k_m / (c d_I)$, so $r_m / r_w = R_{0,m} / R_{0,w} = 1 - s$. At steady state, $V_w^* = (k_w/c) I_w^*$ and $V_m^* = (k_m/c) I_m^*$. From $\dot{I}_w = 0$ with $I_w^* > 0$, $(1 - \mu) r_w T^* = 1$, giving $T^* = 1 / ((1 - \mu) r_w) = \lambda / (d_T (1 - \mu) R_{0,w})$. Substituting $r_w T^* = 1/(1 - \mu)$ and $r_m T^* = (1 - s)/(1 - \mu)$ into $\dot{I}_m = 0$ yields

$$\Bigl(1 - \frac{1 - s}{1 - \mu}\Bigr) I_m^* = \frac{\mu}{1 - \mu}\,I_w^* \iff \frac{s - \mu}{1 - \mu}\,I_m^* = \frac{\mu}{1 - \mu}\,I_w^*,$$

hence $I_m^* / I_w^* = \mu / (s - \mu) > 0$ (since $0 < \mu < s$), and dividing by $1 + I_m^* / I_w^* = s / (s - \mu)$ yields $I_m^* / (I_w^* + I_m^*) = \mu / s$. Finally, summing $\dot{T} + \dot{I}_w + \dot{I}_m = 0$ gives $d_I(I_w^* + I_m^*) = \lambda - d_T T^* > 0$, recovering the displayed total infected-cell equilibrium.

## Depends on

- [Two-strain within-host viral drug-resistance model](two-strain-within-host-viral-resistance-model.md)

## Proof depends on

- [Two-strain within-host viral drug-resistance model](two-strain-within-host-viral-resistance-model.md)

## Sources

- S. Bonhoeffer and M. A. Nowak, "Pre-existence and emergence of drug resistance in HIV-1 infection", *Proceedings of the Royal Society of London, Series B* 264(1382) (1997), 631–637 (pre-treatment mutant equilibrium $\mu / (s - \mu)$ and fraction $\mu / s$), <https://doi.org/10.1098/rspb.1997.0089>.
- R. M. Ribeiro, S. Bonhoeffer, and M. A. Nowak, "The frequency of resistant mutant virus before antiviral therapy", *AIDS* 12(5) (1998), 461–465, <https://doi.org/10.1097/00002030-199805000-00006>.
