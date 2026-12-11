# Replicator dynamics from interaction rates with density-dependent recruitment

**Event-based growth.** Events of type $i$ occur to each individual as independent Poisson processes at rate $\tau^i$, producing on average $W^i$ newborns and killing the participant with probability $d^i$; the population size obeys

$$\dot n = \sum_i n\,\tau^i\big(W^i - d^i\big),$$

so $\tau^iW^i$ and $\tau^id^i$ are the per-capita fertility and mortality rates of event type $i$.

**Focal game with background events.** Single out a focal game played at rate $\tau_F > 0$ and aggregate all other events into a background class with rate $\tau_B = \sum_i\tau_B^i$, mean fertility $W_B$ and mean death probability $d_B$. In the focal game a strategy-$i$ individual survives with probability $s_i(q)$ and its survivors produce $V_i(q) = \sum_j q_js_i(e_j)W_i(e_j)$ offspring, where $q$ is the vector of strategy frequencies; newborns are recruited with density-dependent juvenile survival $1 - n/K$, where $K > 0$ is the carrying capacity. After rescaling time by $\tau_F$ and writing $\theta = \tau_B/\tau_F$, $\Phi = \theta W_B$, $\Psi = \theta d_B$:

**Proposition.** At every time at which $n \ne 0$, the strategy frequencies $q_i = n_i/n$ lie in the simplex, and they and the population size satisfy

$$\dot q_i = q_i\Big[\Big(V_i - \sum_jq_jV_j\Big)\Big(1 - \frac nK\Big) + s_i - \sum_jq_js_j\Big],$$

$$\dot n = n\Big[\Big(\Phi + \sum_iq_iV_i\Big)\Big(1 - \frac nK\Big) + \sum_iq_is_i - 1 - \Psi\Big],$$

and, for fixed $q$ in the simplex with $\Phi + \sum_iq_iV_i > 0$, let

$$\tilde n = \Big(1 - \frac{\Psi + 1 - \sum_iq_is_i}{\Phi + \sum_iq_iV_i}\Big)K$$

be the density nullcline. Then the right-hand side of the size equation at this fixed $q$ vanishes at $\tilde n$ and equals $n\,(\Phi + \sum_iq_iV_i)\,(\tilde n - n)/K$, and every solution of the size equation at this fixed $q$ that is defined for all $t \ge 0$ and has $n(0) > 0$ tends to $\tilde n$ when $\tilde n > 0$ and to $0$ when $\tilde n \le 0$.

## Remarks

The source leaves $K > 0$, $\tau_F > 0$ and $n \ne 0$ implicit. It calls $K$ "the carrying capacity (maximum environmental load, Hui 2006)" (Appendix 1), which enters through the juvenile survival $(1 - n/K)$ and the density nullcline, Eq. (8); it rescales time by $\tau_F$: "After a change of timescale $\tilde{t}=t\tau_F$, $\tau_F$ vanishes and $\tau_B$ transforms into $\theta =\tau_B/\tau_F$" ("The general model", before Eq. (4)); and it defines the frequencies by "Letting $q_i=n_i/n$" (before Eq. (6)), with $n = \sum n_i$ (Appendix 1).

**The source's claims beyond the statement above.** K. Argasinski and M. Broom (2018), "The general model", "Background fitness as the aggregated outcomes of background events": "The attractor of the population size is given by the nontrivial zero of the right-hand side of Eq. (7), constituting the density nullcline", its Eq. (8). This claim does not hold when $\tilde n < 0$; see the description for a counterexample. Caption of Fig. 6: "For the dynamics-based approach, the intersection describing the Hawk invasion barrier is in the region of extinction, since the stable population size is negative". Section "Background fitness as the aggregated outcomes of background events", after the change of timescale: "Note that letting $\tau_F$ tend to zero, i.e. letting $\theta$ tend to $\infty$, implies the weak selection limit where the impact of the focal game on the ecological dynamics vanishes; thus the eco-evolutionary feedback is broken" and "The parameter $\theta$ can be interpreted as the average number of background events between two focal interactions." Section "Two distinct approaches to background fitness": "traditionally in evolutionary games, a background fitness is represented by a background payoff which is the strategically neutral element of the payoff function (such as a constant added to all entries of the payoff matrix). But in our case, we have two separate payoffs described in distinct units (numbers of births and probability of survival)."

## Informally uses

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Related topics

- [Event-based focal-game model with background events and density-dependent recruitment](../model.md): the same source's model, in a separate formal development.

## Sources

- K. Argasinski, M. Broom, "Interaction rates, vital rates, background fitness and replicator dynamics: how to embed evolutionary game structure into realistic population dynamics", Theory in Biosciences 137(1) (2018) 33–50, The general model, Eqs (1)–(8), <https://doi.org/10.1007/s12064-017-0257-y>, PMCID PMC5893772.
