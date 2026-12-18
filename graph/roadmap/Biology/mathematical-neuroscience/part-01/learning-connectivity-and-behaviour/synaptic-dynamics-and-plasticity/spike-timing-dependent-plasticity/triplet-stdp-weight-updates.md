# Weight jumps in all-to-all triplet STDP

Fix all-to-all detector traces $r_1,r_2,o_1,o_2$ on disjoint presynaptic and postsynaptic spike sets $S_{\mathrm{pre}}$ and $S_{\mathrm{post}}$. Let $A_2^-,A_3^-,A_2^+,A_3^+$ be nonnegative real amplitudes. The synaptic weight $w$ is constant between spikes and has jump $\Delta w(t)=w(t)-w(t^-)$ at a spike time $t$, given by

$$
\Delta w(t)=\begin{cases}
-o_1(t^-)\bigl(A_2^-+A_3^-r_2(t^-)\bigr), & t\in S_{\mathrm{pre}},\\
r_1(t^-)\bigl(A_2^++A_3^+o_2(t^-)\bigr), & t\in S_{\mathrm{post}}.
\end{cases}
$$

The superscript $t^-$ in each trace argument denotes evaluation immediately before the spike. Setting $A_3^-=0$ makes $r_2$ unnecessary; also setting $A_2^+=0$ removes pair potentiation.

## Depends on

- [All-to-all detector traces for triplet STDP](all-to-all-triplet-stdp-traces.md)

## Proof depends on

None.

## Sources

- J.-P. Pfister and W. Gerstner, "Triplets of spikes in a model of spike timing-dependent plasticity," Journal of Neuroscience 26(38) (2006), 9673–9682, doi:10.1523/JNEUROSCI.1425-06.2006, Materials and Methods, pp. 9674–9675, Eqs. (3)–(4) and the minimal-model prescriptions on p. 9675.
