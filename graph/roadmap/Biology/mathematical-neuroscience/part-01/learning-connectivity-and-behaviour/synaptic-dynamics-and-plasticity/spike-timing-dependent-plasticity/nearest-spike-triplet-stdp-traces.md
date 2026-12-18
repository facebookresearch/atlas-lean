# Nearest-spike detector traces for triplet STDP

Use the spike-set and decay-time assignments $(S_z,\tau_z)$ of the all-to-all detector traces for $z\in\{r_1,r_2,o_1,o_2\}$. For a time $t$, if $S_z$ has a spike at or before $t$, let $s_z(t)$ be the latest such spike. Define the right-continuous nearest-spike trace by

$$
z(t)=\begin{cases}
\exp\!\left(-\dfrac{t-s_z(t)}{\tau_z}\right), & \text{if such a spike exists},\\
0, & \text{otherwise}.
\end{cases}
$$

At its assigned spike times the trace resets to one rather than increasing by one; between those spikes it decays with time constant $\tau_z$.

## Depends on

- [All-to-all detector traces for triplet STDP](all-to-all-triplet-stdp-traces.md)

## Proof depends on

None.

## Sources

- J.-P. Pfister and W. Gerstner, "Triplets of spikes in a model of spike timing-dependent plasticity," Journal of Neuroscience 26(38) (2006), 9673–9682, doi:10.1523/JNEUROSCI.1425-06.2006, Materials and Methods, Fig. 1C on p. 9674 and the nearest-spike detector prescription on p. 9675.
