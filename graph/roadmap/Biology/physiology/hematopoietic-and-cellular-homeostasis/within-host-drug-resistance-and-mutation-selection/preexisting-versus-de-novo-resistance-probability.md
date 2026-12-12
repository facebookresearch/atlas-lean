# Pre-existing versus de novo drug-resistance emergence probability

In a Poisson branching-process approximation of resistant-mutant emergence under antiviral therapy, treatment-failure probability separates into exact exponential expressions for pre-existing resistant cells present at therapy start and de novo mutants generated during wild-type decay.

**Theorem (Pre-existing versus de novo emergence probabilities).** Suppose therapy begins at $t = 0$ with a resistant strain having independent single-lineage establishment probability $p_{\mathrm{est}} \in (0, 1]$. Assume:

**1. (Pre-existing resistant pool.)** The count $M_0$ of pre-existing resistant infected cells at $t = 0$ follows $\operatorname{Poisson}(\Lambda_{\mathrm{pre}})$ with mean $\Lambda_{\mathrm{pre}} = N_{\mathrm{eff}} \mu / s > 0$ (from [pre-treatment mutation–selection balance](pretreatment-mutation-selection-equilibrium-mutant-frequency.md) for effective population size $N_{\mathrm{eff}} > 0$).

**2. (De novo generation during therapy.)** Independently of $M_0$, de novo resistant infected cells arise after $t = 0$ as an inhomogeneous Poisson process of rate $\mu (1 - \varepsilon_w) \beta_w T(t) V_w(t)$ with finite total expected count

$$\Lambda_{\mathrm{dn}} = \mu \int_0^\infty (1 - \varepsilon_w)\,\beta_w\,T(t)\,V_w(t)\,dt < \infty,$$

each independently establishing with probability $p_{\mathrm{est}}$.

Then the probabilities of emergence from pre-existing resistance, from de novo mutation, and from either route are

$$P_{\mathrm{pre}} = 1 - e^{-p_{\mathrm{est}} \Lambda_{\mathrm{pre}}}, \qquad P_{\mathrm{dn}} = 1 - e^{-p_{\mathrm{est}} \Lambda_{\mathrm{dn}}},$$

$$P_{\mathrm{total}} = 1 - e^{-p_{\mathrm{est}} (\Lambda_{\mathrm{pre}} + \Lambda_{\mathrm{dn}})}.$$

In particular, pre-existing resistance is the dominant source of emergence ($P_{\mathrm{pre}} > P_{\mathrm{dn}}$) if and only if $\Lambda_{\mathrm{pre}} > \Lambda_{\mathrm{dn}}$.

**Proof sketch.** Independent $p_{\mathrm{est}}$-thinning of a $\operatorname{Poisson}(\Lambda)$ random variable yields a $\operatorname{Poisson}(p_{\mathrm{est}} \Lambda)$ number of establishing lineages, whose probability of being at least $1$ is $1 - e^{-p_{\mathrm{est}} \Lambda}$. Applying this to $M_0 \sim \operatorname{Poisson}(\Lambda_{\mathrm{pre}})$ and to the total de novo count $M_{\mathrm{dn}} \sim \operatorname{Poisson}(\Lambda_{\mathrm{dn}})$, independence of $M_0$ and $M_{\mathrm{dn}}$ yields

$$1 - P_{\mathrm{total}} = (1 - P_{\mathrm{pre}})(1 - P_{\mathrm{dn}}) = e^{-p_{\mathrm{est}}(\Lambda_{\mathrm{pre}} + \Lambda_{\mathrm{dn}})}.$$

Strict monotonicity of $u \mapsto 1 - e^{-p_{\mathrm{est}} u}$ for $p_{\mathrm{est}} > 0$ implies $P_{\mathrm{pre}} > P_{\mathrm{dn}}$ if and only if $\Lambda_{\mathrm{pre}} > \Lambda_{\mathrm{dn}}$.

## Depends on

- [Pre-treatment mutation–selection balance of resistant mutants](pretreatment-mutation-selection-equilibrium-mutant-frequency.md)

## Proof depends on

- [Pre-treatment mutation–selection balance of resistant mutants](pretreatment-mutation-selection-equilibrium-mutant-frequency.md)

## Sources

- R. M. Ribeiro and S. Bonhoeffer, "Production of resistant HIV mutants during antiretroviral therapy", *Proceedings of the National Academy of Sciences* 97(14) (2000), 7681–7686 (comparison of pre-existing versus therapy-generated resistant mutants), <https://doi.org/10.1073/pnas.97.14.7681>.
- H. K. Alexander and S. Bonhoeffer, "Pre-existence and emergence of drug resistance in a generalized model of intra-host viral dynamics", *Epidemics* 4(4) (2012), 187–202, <https://doi.org/10.1016/j.epidem.2012.10.001>.
