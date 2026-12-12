# Therapeutic strain-replacement threshold

Under constant antiviral therapy in the mutation-free two-strain competition limit, the resistant-only equilibrium exists and resists wild-type invasion if and only if the mutant's treated reproduction number exceeds both one and the wild-type's treated reproduction number, defining the exact drug-efficacy selection window.

**Theorem.** Consider the [two-strain within-host viral resistance model](two-strain-within-host-viral-resistance-model.md) in the pure-competition limit ($\mu = 0$) under constant efficacies $\varepsilon_w, \varepsilon_m \in [0, 1)$, with untreated reproduction numbers $R_{0,w} > R_{0,m} > 0$ and fitness cost $s = 1 - R_{0,m} / R_{0,w} \in (0, 1)$. Define the treated reproduction numbers

$$R_w(\varepsilon_w) = (1 - \varepsilon_w)\,R_{0,w}, \qquad R_m(\varepsilon_m) = (1 - \varepsilon_m)\,R_{0,m}.$$

Away from the threshold boundaries $R_w = 1$, $R_m = 1$, and $R_w = R_m$, the equilibria and linear invasion stability partition into three regimes:

**1. (Complete viral suppression.)** When $\max(R_w(\varepsilon_w), R_m(\varepsilon_m)) < 1$, the infection-free equilibrium $(\lambda/d_T, 0, 0, 0, 0)$ is the unique nonnegative equilibrium and is locally asymptotically stable.

**2. (Wild-type dominance.)** When $R_w(\varepsilon_w) > \max(1, R_m(\varepsilon_m))$, the wild-type-only equilibrium exists and resists invasion by the mutant (the mutant invasion reproduction number is $R_m / R_w < 1$).

**3. (Resistant strain dominance.)** The resistant-only equilibrium exists and resists invasion by the wild-type (with wild-type invasion ratio $R_w / R_m < 1$) if and only if $R_m(\varepsilon_m) > \max(1, R_w(\varepsilon_w))$, equivalently

$$\varepsilon_m < 1 - \frac{1}{R_{0,m}} \qquad \text{and} \qquad \varepsilon_w > 1 - (1 - \varepsilon_m)(1 - s).$$

**Proof sketch.** At the infection-free equilibrium $T_0 = \lambda/d_T$, the $(I_w, V_w)$ and $(I_m, V_m)$ blocks decouple with basic reproduction numbers $R_w$ and $R_m$, giving (1). At the wild-type-only equilibrium, $T_w^* = \lambda / (d_T R_w)$ (from the [basic viral dynamics model](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)), so the mutant's linear invasion reproduction number is $(1 - \varepsilon_m) \beta_m k_m T_w^* / (d_I c) = R_m / R_w$, giving (2). Symmetrically, at the mutant-only equilibrium $T_m^* = \lambda / (d_T R_m)$, the wild-type invasion ratio is $R_w / R_m < 1$ iff $R_m > R_w$, and substituting $R_{0,m} = (1 - s) R_{0,w}$ yields $(1 - \varepsilon_m)(1 - s) > 1 - \varepsilon_w$, proving (3).

## Remarks

On the boundary $R_w = R_m > 1$, a line of coexistence equilibria connects the two single-strain equilibria, whereas at $R_w = 1$ or $R_m = 1$ the corresponding single-strain equilibrium undergoes a transcritical bifurcation with the infection-free state.

## Depends on

- [Two-strain within-host viral drug-resistance model](two-strain-within-host-viral-resistance-model.md)
- [Basic viral dynamics model and its within-host basic reproductive number](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)
- [Mutant selection window and wild-type growth window](../../../pharmacokinetics/drug-resistance-and-therapy-optimization/mutant-selection-window/mutant-selection-window-and-wild-type-growth-window.md)

## Proof depends on

- [Two-strain within-host viral drug-resistance model](two-strain-within-host-viral-resistance-model.md)
- [Basic viral dynamics model and its within-host basic reproductive number](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)

## Sources

- S. Bonhoeffer, R. M. May, G. M. Shaw, and M. A. Nowak, "Virus dynamics and drug therapy", *Proceedings of the National Academy of Sciences* 94(13) (1997), 6971–6976, <https://doi.org/10.1073/pnas.94.13.6971>.
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press (2000), Chapter 8, <https://www.worldcat.org/oclc/44693622>.
