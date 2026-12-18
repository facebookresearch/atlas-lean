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

The source leaves $K > 0$, $\tau_F > 0$ and $n \ne 0$ implicit. It calls $K$ the carrying capacity, the maximal load the environment bears, after Hui (2006) (Appendix 1), which enters through the juvenile survival $(1 - n/K)$ and the density nullcline, Eq. (8); it rescales time by $\tau_F$: with the new timescale $\tilde{t}=t\tau_F$, $\tau_F$ disappears and $\tau_B$ becomes $\theta =\tau_B/\tau_F$ ("The general model", before Eq. (4)); and it defines the frequencies as $q_i=n_i/n$ (before Eq. (6)), with $n = \sum n_i$ (Appendix 1).

**The source's claims beyond the statement above.** K. Argasinski and M. Broom (2018), "The general model", "Background fitness as the aggregated outcomes of background events": the population size is attracted to the point where the right-hand side of Eq. (7) has its nontrivial zero, which forms the density nullcline, its Eq. (8). This claim does not hold when $\tilde n < 0$; see the description for a counterexample. Caption of Fig. 6: in the dynamics-based approach the intersection that describes the Hawk invasion barrier lies in the extinction region, because the stable population size is below zero. Section "Background fitness as the aggregated outcomes of background events", after the change of timescale: letting $\tau_F$ go to zero, that is $\theta$ go to $\infty$, gives the weak selection limit, in which the focal game no longer affects the ecological dynamics, so that the eco-evolutionary feedback is cut; and $\theta$ may be read as how many background events occur, on average, from one focal interaction to the next. Section "Two distinct approaches to background fitness": in evolutionary games, background fitness is traditionally modelled by a background payoff, an element of the payoff function that is neutral with respect to strategy (for instance the same constant added to every entry of the payoff matrix), whereas in the source's model there are two payoffs kept apart, measured in different units (birth counts and survival probability).

## Informally uses

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Related topics

- [Event-based focal-game model with background events and density-dependent recruitment](../model.md): the same source's model, in a separate formal development.

## Sources

- K. Argasinski, M. Broom, "Interaction rates, vital rates, background fitness and replicator dynamics: how to embed evolutionary game structure into realistic population dynamics", Theory in Biosciences 137(1) (2018) 33–50, The general model, Eqs (1)–(8), <https://doi.org/10.1007/s12064-017-0257-y>, PMCID PMC5893772.
