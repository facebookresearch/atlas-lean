# All-to-all detector traces for triplet STDP

Let $S_{\mathrm{pre}}$ and $S_{\mathrm{post}}$ be disjoint subsets of $\mathbb{R}$ representing presynaptic and postsynaptic spike times, respectively, with finitely many spikes in each bounded interval. Assign the traces $r_1,r_2,o_1,o_2$ to the spike-set and decay-time pairs $(S_{\mathrm{pre}},\tau_+)$, $(S_{\mathrm{pre}},\tau_x)$, $(S_{\mathrm{post}},\tau_-)$, and $(S_{\mathrm{post}},\tau_y)$, respectively. All decay times are positive, with $\tau_x>\tau_+$. For a trace $z$ with assigned pair $(S_z,\tau_z)$, assume the following sum is finite at every $t$ and define the right-continuous trace by

$$
z(t)=\sum_{s\in S_z,\ s\le t}\exp\!\left(-\frac{t-s}{\tau_z}\right).
$$

Thus $z'(t)=-z(t)/\tau_z$ away from $S_z$, and $z(t)=z(t^-)+1$ at each $t\in S_z$, where $z(t^-)$ is the limit from times strictly before $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-P. Pfister and W. Gerstner, "Triplets of spikes in a model of spike timing-dependent plasticity," Journal of Neuroscience 26(38) (2006), 9673–9682, doi:10.1523/JNEUROSCI.1425-06.2006, Materials and Methods, p. 9674, Eqs. (1)–(2) and Fig. 1B.
