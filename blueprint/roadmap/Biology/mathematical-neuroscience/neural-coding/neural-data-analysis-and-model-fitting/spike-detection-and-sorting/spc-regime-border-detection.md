# SPC regime-border detection

This page is about where the superparamagnetic regime of superparamagnetic clustering (SPC) of spike features ends on the temperature path. Above that temperature the partitions break the data into many small clusters, so the question is which temperatures to drop from cluster selection.

**Setting.** Superparamagnetic clustering gives partitions at temperatures $T_0 < T_1 < \dots$; at each $T_i$ let $C^{T_i}_1, C^{T_i}_2, \dots$ be the clusters sorted by decreasing size, so that $C^{T_i}_1$ is the principal (largest) cluster. $|C|$ is the number of spikes in cluster $C$. $LI_{T_i}$ is the largest increment of a non-principal cluster defined below, and $\mathrm{Thr}_{\mathrm{border}}$ is a threshold parameter.

**Definition.** With the largest increment $LI_{T_i} = \max_{j > 1}\big(|C^{T_i}_j| - |C^{T_{i-1}}_j|\big)$, the end of the superparamagnetic regime is
$$T_B = \min\Big\{T_i : \frac{|C^{T_i}_1| + LI_{T_i}}{|C^{T_{i-1}}_1|} < \mathrm{Thr}_{\mathrm{border}}\Big\},$$
and partitions at $T_i \ge T_B$ are discarded (overclustering): the principal cluster has shattered beyond what one new cluster explains.

## Expansion

In the source the default was $\mathrm{Thr}_{\mathrm{border}} = 0.4$ (results insensitive between $0.25$ and $0.45$).

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, Regime border detection, Eq. (3), <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
