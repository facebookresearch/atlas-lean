# Overlap-coefficient inclusion criterion

This page is about clusters picked at different temperatures of superparamagnetic clustering (SPC) of spike features. The same group of spikes can appear at several temperatures, so the question is how to find such double detections and which copy to keep.

**Setting.** Superparamagnetic clustering gives partitions at temperatures $T_0 < T_1 < \dots$; at each $T_n$ let $C^{T_n}_1, C^{T_n}_2, \dots$ be the clusters sorted by decreasing size. $|C|$ is the number of spikes in cluster $C$. The selected clusters are the candidate clusters picked from these partitions. $k_O$ is a constant in $[0, 1]$.

**Definition.** With the overlap coefficient
$$O^{T_n, T_m}_{i,j} = \frac{|C^{T_n}_i \cap C^{T_m}_j|}{\min(|C^{T_n}_i|, |C^{T_m}_j|)} \in [0, 1],$$
equal to $1$ iff one cluster contains the other, two selected clusters with $O \ge k_O$ are treated as the same cluster and only the one at the higher temperature is kept.

## Expansion

The overlap coefficient is the Szymkiewicz–Simpson coefficient; using the minimum in the denominator makes nested clusters (the same cluster appearing at successive temperatures) score $1$. In the source the default was $k_O = 0.9$.

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, inclusion criterion, Eq. (4), <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
