# When R0 decreases with health-care capacity

This page is about how the basic reproduction number $R_0$ of a delayed SEIR model with health-care-capacity-dependent rates changes with the capacity level $c$. It answers for which recovery and death parameters more access to care lowers $R_0$.

**Model.** A population with births at constant rate $b > 0$ and natural death rate $d > 0$ is split into susceptible $S$, exposed $E$, infectious $I$ and recovered $R$ individuals. Transmission is mass action with rate $\beta > 0$, the latent period is a fixed delay $\tau \ge 0$ with survival factor $e^{-d\tau}$, and $\gamma > 0$ is the progression factor into $I$. A constant $c \in [0, 1]$ measures how much of the health-care capacity is available to infectious individuals: the recovery rate is $\alpha_1 + \alpha_2 c$ and the disease-induced death rate is $\mu_1 + \mu_2 (1 - c)$, with $\alpha_1, \alpha_2, \mu_1, \mu_2 \ge 0$, so $c = 1$ gives the maximal recovery and minimal death rate. Write

$$K(c) = \mu_1 + \mu_2 (1 - c) + \alpha_1 + \alpha_2 c + d$$

and let

$$R_0 = \frac{b \beta \gamma e^{-d\tau}}{d\, K(c)}$$

be the basic reproduction number of the model, regarded as a function of the capacity level $c \in [0, 1]$ with all other parameters fixed.

**Lemma.** $R_0$ is a decreasing function of the capacity level $c$ exactly when $\alpha_2 > \mu_2$, that is, when access to care raises the recovery rate by more than it lowers the death rate.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

The lemma follows from $K(c) = \mu_1 + \mu_2 + \alpha_1 + d + (\alpha_2 - \mu_2) c$.

## Sources

- S. Çakan, "Dynamic analysis of a mathematical model with health care capacity for COVID-19 pandemic", *Chaos, Solitons & Fractals* 139 (2020) 110033, Section 2.3, Eq. (8) (the formula for $R_0$); the monotonicity in $c$ is derived here. <https://doi.org/10.1016/j.chaos.2020.110033> (PMC7305938).
