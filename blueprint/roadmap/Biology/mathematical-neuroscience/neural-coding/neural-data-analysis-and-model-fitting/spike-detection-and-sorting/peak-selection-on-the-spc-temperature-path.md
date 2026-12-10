# Peak selection on the SPC temperature path

This page is about how candidate clusters are picked from the family of partitions that superparamagnetic clustering (SPC) of spike features gives at increasing temperatures. A cluster can appear at a different temperature for each neuron, so the question is which clusters, at which temperatures, to take.

**Setting.** Superparamagnetic clustering gives partitions at temperatures $T_0 < T_1 < \dots$; at each $T_n$ let $C^{T_n}_1, C^{T_n}_2, \dots$ be the clusters sorted by decreasing size, with $|C^{T_{-1}}_i| = 0$. Here $|C|$ is the number of spikes in cluster $C$, and $N_{\mathrm{inc}}$ is a parameter: the minimum number of spikes by which a cluster must grow from one temperature to the next.

**Definition.** Select every cluster with
$$|C^{T_n}_i| - |C^{T_{n-1}}_i| \ge N_{\mathrm{inc}},$$
together with all larger clusters $C^{T_n}_j$, $j < i$, of the same partition.

## Expansion

In the source the temperatures ran from $0$ to $0.25$ in steps of $0.01$.

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, Description of the New Sorting Implementation, peak selection, Eq. (2), <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
