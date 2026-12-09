# Two-strain within-host viral drug-resistance model

The two-strain within-host viral resistance model couples uninfected target cells to drug-sensitive wild-type and drug-resistant mutant viral populations linked by point mutation during infection and differential drug efficacies.

**Definition.** Extending the [basic viral dynamics model](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md), let $T(t) \ge 0$ be uninfected target cells, $(I_w(t), V_w(t)) \in \mathbb{R}_{\ge 0}^2$ be wild-type infected cells and virions, and $(I_m(t), V_m(t)) \in \mathbb{R}_{\ge 0}^2$ be drug-resistant mutant infected cells and virions. Fix positive parameters $\lambda, d_T, \beta_w, \beta_m, d_I, k_w, k_m, c > 0$, forward mutation probability per wild-type infection event $\mu \in [0, 1)$, and constant antiviral inhibition efficacies $\varepsilon_w, \varepsilon_m \in [0, 1)$ blocking wild-type and mutant infection, respectively. Neglecting back-mutation from mutant to wild-type, the **two-strain within-host viral resistance ODE system** is

$$\frac{dT}{dt} = \lambda - d_T T - (1 - \varepsilon_w)\beta_w T V_w - (1 - \varepsilon_m)\beta_m T V_m,$$

$$\frac{dI_w}{dt} = (1 - \mu)(1 - \varepsilon_w)\beta_w T V_w - d_I I_w, \qquad \frac{dV_w}{dt} = k_w I_w - c V_w,$$

$$\frac{dI_m}{dt} = \mu(1 - \varepsilon_w)\beta_w T V_w + (1 - \varepsilon_m)\beta_m T V_m - d_I I_m, \qquad \frac{dV_m}{dt} = k_m I_m - c V_m.$$

The untreated strain basic reproduction numbers are $R_{0,w} = \lambda \beta_w k_w / (d_T d_I c)$ and $R_{0,m} = \lambda \beta_m k_m / (d_T d_I c)$, and the mutant's relative replication fitness cost is $s = 1 - R_{0,m} / R_{0,w}$.

## Depends on

- [Basic viral dynamics model and its within-host basic reproductive number](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)

## Proof depends on

None.

## Sources

- S. Bonhoeffer, R. M. May, G. M. Shaw, and M. A. Nowak, "Virus dynamics and drug therapy", *Proceedings of the National Academy of Sciences* 94(13) (1997), 6971–6976, <https://doi.org/10.1073/pnas.94.13.6971>.
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press (2000), Chapter 8 (two-strain resistance model), <https://www.worldcat.org/oclc/44693622>.
