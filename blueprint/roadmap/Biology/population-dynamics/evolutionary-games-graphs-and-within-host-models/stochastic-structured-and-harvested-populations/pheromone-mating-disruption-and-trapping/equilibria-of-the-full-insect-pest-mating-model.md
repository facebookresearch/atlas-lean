# Equilibria of the full insect pest mating model

This page concerns the full mating-structured insect pest model, in which the mating rate is limited when males are scarce. It asks which equilibria this model has, and how stable they are, when the population persists and males are abundant at the endemic equilibrium.

**Model.** Let $I$ be the immature stages (eggs, larvae, pupae), $Y$ the unmated females, $F$ the mated (fertilized) females and $M$ the males of an insect pest. Eggs are laid by mated females at rate $b$ with logistic limitation by the carrying capacity $K$ of immatures; immatures mature at rate $\nu_I$, a fraction $r \in (0,1)$ becoming females; one male can fertilize $\gamma$ females; unmated females become mated at rate $\nu_Y$ when males are abundant and mated females return to the unmated class at rate $\delta$; $\mu_I, \mu_Y, \mu_F, \mu_M$ are mortality rates. All parameters are positive:

$$ \dot I = b\Big(1-\frac IK\Big)F - (\nu_I+\mu_I)I, \quad \dot Y = r\nu_I I - \nu_Y \min\Big\{\frac{\gamma M}{Y},1\Big\} Y + \delta F - \mu_Y Y, \quad \dot F = \nu_Y \min\Big\{\frac{\gamma M}{Y},1\Big\} Y - (\delta+\mu_F)F, \quad \dot M = (1-r)\nu_I I - \mu_M M. $$

In the male-abundance region $Y < \gamma M$ the mating rate is $\nu_Y$. Define the basic offspring number

$$ \mathcal N_0 = \frac{b\,r\,\nu_I\,\nu_Y}{(\nu_I+\mu_I)\big((\nu_Y+\mu_Y)(\delta+\mu_F) - \delta\nu_Y\big)}, $$

the spectral radius of the next-generation matrix of the male-abundance system at the trivial equilibrium, and let $D = (\nu_Y+\mu_Y)(\delta+\mu_F)-\delta\nu_Y > 0$. Let $TE$ be the trivial equilibrium $I = Y = F = M = 0$. When $\mathcal N_0 > 1$, let

$$ I^* = \Big(1-\frac1{\mathcal N_0}\Big)K, \qquad Y^* = \frac{r\nu_I(\delta+\mu_F)}{D}\,I^*, \qquad F^* = \frac{r\nu_I\nu_Y}{D}\,I^*, \qquad M^* = \frac{(1-r)\nu_I}{\mu_M}\,I^*, $$

the positive equilibrium of the male-abundance system, that is, of the model with mating rate $\nu_Y$.

**Theorem.** For the full model with the $\min$ mating term, if $\mathcal N_0 > 1$ and the equilibrium lies in the male-abundance region ($Y^* < \gamma M^*$), then the only equilibria are $TE$, which is unstable, and $EE^* = (I^*,Y^*,F^*,M^*)$, which is asymptotically stable.

## Expansion

Under male scarcity the analogous system has its own offspring number, and the condition $Y^* < \gamma M^*$ forces its equilibrium back into the male-abundance region.

## Sources

- Roumen Anguelov, Claire Dufourd, Yves Dumont, "Mathematical model for pest-insect control using mating disruption and trapping", arXiv:1608.04880 (2016): Section 2, Theorem 3. <https://doi.org/10.48550/arXiv.1608.04880> Published version: Applied Mathematical Modelling 52 (2017), 437-457, <https://doi.org/10.1016/j.apm.2017.07.060>.
