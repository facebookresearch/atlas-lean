# Silent period and burst after a level step

This page is about the transient response of the adaptive-threshold spiking model when the input level changes suddenly from one constant value to another. It asks how long the neuron stays silent after the level drops, and how many spikes it fires after the level rises.

Let $I(t)$ be a continuous input and let the threshold $\theta(t)$ obey

$$\tau_\theta\,\frac{d\theta}{dt} = a\,I(t) - \theta(t), \qquad a \ge 0,$$

where $\tau_\theta > 0$ is the time constant of the threshold and $a$ is a fixed parameter, with a spike at each time $s$ where $\theta(s) = I(s)$, after which the threshold is multiplied by $\rho > 1$ ($\theta \mapsto \rho\theta$). A step change of level from $I_1$ to $I_2$ means that the input level is $I_1 > 0$ before some time and $I_2 > 0$ after it, with $I_1 \ne I_2$. Let $v_1 > 0$ be the average threshold at the old level and $v_2 = (I_2/I_1)\,v_1$ the average threshold at the new level.

For a decrease ($I_2 < I_1$), the silent period is estimated as the time $T$ that a threshold decaying with no spike as $e^{-t/\tau_\theta}v_1$ takes to reach $v_2$, so that $e^{-T/\tau_\theta}v_1 = v_2$. For an increase ($I_2 > I_1$), the number of spikes in the burst is estimated as the number $n$ of resets $\theta \mapsto \rho\theta$, one per spike, that bring the threshold from $v_1$ to $v_2$ when only these jumps are counted and not the change of the threshold between spikes, so that $\rho^n v_1 = v_2$. In the statement below, a silent period of about $X$ means that this estimate $T$ equals $X$, and a burst of about $Y$ spikes means that this estimate $n$ equals $Y$. Here $\log$ is the natural logarithm, and the level change in decibels is $20\log_{10}(I_2/I_1)$, a fixed multiple of $\log(I_2/I_1)$.

**Proposition.** After a step change of level from $I_1$ to $I_2$ (time constant $\tau_\theta$ restored), a decrease produces a silent period of about $\tau_\theta\log(I_1/I_2)$ and an increase produces a burst of about $\log(I_2/I_1)/\log\rho$ spikes, both proportional to the level change in decibels.

## Expansion

After a level drop the threshold must relax by the factor $I_2/I_1$, taking time $\tau_\theta\log(I_1/I_2)$; after a rise it must climb by $I_2/I_1$ in jumps of $\rho$.

## Sources

- R. Brette, "Spiking models for level-invariant encoding", Frontiers in Computational Neuroscience 5 (2012) 63, <https://doi.org/10.3389/fncom.2011.00063>, PMCID PMC3254166. Appendix A.
