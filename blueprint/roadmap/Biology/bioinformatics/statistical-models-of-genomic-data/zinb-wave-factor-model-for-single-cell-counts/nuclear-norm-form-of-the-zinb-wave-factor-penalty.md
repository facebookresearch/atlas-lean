# Nuclear-norm form of the ZINB-WaVE factor penalty

**Lemma.** For any finite real $n \times J$ matrix $R$ and positive scalars $s, t$,

$$\min_{S,T:\ R = ST}\ \frac12\big(s\|S\|^2 + t\|T\|^2\big) = \sqrt{st}\,\|R\|_*,$$

where $\|\cdot\|$ is the Frobenius norm and $\|R\|_* = \operatorname{tr}\big((R^\top R)^{1/2}\big)$ is the nuclear norm, with the positive semidefinite matrix square root. The minimum ranges over all finite factor widths $K$, with $S$ of size $n \times K$ and $T$ of size $K \times J$, and is attained. If $R = R_L R_\Sigma R_R$ is a thin singular value decomposition with $\min(n,J)$ directions, $R_\Sigma$ diagonal with nonnegative singular values (zeros allowed), orthonormal columns of $R_L$ and orthonormal rows of $R_R$, a minimizer is

$$S = (t/s)^{1/4} R_L R_\Sigma^{1/2}, \qquad T = (s/t)^{1/4} R_\Sigma^{1/2} R_R .$$

These factors reconstruct $R$.

**Corollary (balanced penalty).** For an $n \times J$ matrix $R$ with positive dimensions $n,J$ and $\epsilon > 0$,

$$\min_{W,\alpha:\ R = W\alpha}\ \frac{\epsilon}{2}\Big(\frac1n\|W\|^2 + \frac1J\|\alpha\|^2\Big) = \frac{\epsilon}{\sqrt{nJ}}\|R\|_*,$$

where the minimum ranges over all finite factor widths, attained at $W = (n/J)^{1/4}R_L R_\Sigma^{1/2}$, $\alpha = (J/n)^{1/4}R_\Sigma^{1/2}R_R$ for the same thin singular value decomposition. These factors reconstruct $R$. At this optimum, for each of the $\min(n,J)$ factor directions $k$,

$$\frac1n\sum_{i=1}^n W_{ik}^2 = \frac1J\sum_{j=1}^J \alpha_{kj}^2 = \frac{(R_\Sigma)_{kk}}{\sqrt{nJ}}.$$

## Remarks

The source's claims beyond the statement above. "In particular, from Lemma 1, we easily deduce the following characterization of the penalty on *W* and *α*, which shows that the entries in the matrices *W* and *α* have similar standard deviation after optimization" (D. Risso et al., Nature Communications 9 (2018) 284, Methods, sentence introducing Corollary 1).

## Sources

- D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit, J.-P. Vert, "A general and flexible method for signal extraction from single-cell RNA-seq data", Nature Communications 9 (2018) 284, Methods, Lemma 1 and Corollary 1, <https://doi.org/10.1038/s41467-017-02554-5>, PMCID PMC5773593.
