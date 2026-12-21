# Exchangeable weight of a discrete distribution

**Latent weight.** Let $\mathcal{P}$ be the probability measures on a finite set $\Omega$ and $\mathcal{Q}\subseteq\mathcal{P}$ a nonempty model class. The *latent weight* of $\mathcal{Q}$ in $P\in\mathcal{P}$ is

$$\lambda_{\mathcal{Q}}(P)=\sup\{\lambda\in[0,1]:\ P\ge\lambda Q\text{ pointwise for some }Q\in\mathcal{Q}\}.$$

Nonemptiness makes $\lambda=0$ feasible.

**Exchangeable weight.** Take $\Omega=\mathcal{X}^d$ for a finite set $\mathcal{X}$ (for example $d$ CpG sites read on one DNA fragment, $\mathcal{X}$ = methylated/unmethylated) and $\mathcal{Q}=\mathcal{E}$, the exchangeable distributions, those invariant under every permutation of the coordinates. The *exchangeable weight* of $P$ is $\lambda_{\mathcal{E}}(P)$.

## Remarks

The source's claims beyond the statement above. See [Latent weight as a contamination fraction](../../latent-weight-eq-s-sup-mixture.md) for the mixture interpretation and [Latent weight of a closed model class](../../latent-weight-of-is-closed.md) for Pearson and Lladser's results under closure in total variation (Section 2, Theorems 2.2 and 2.3). Their [exchangeable weight formula](../../latent-weight-exchangeable-distributions.md), [mixture result](../../latent-weight-exchangeable-of-mixture.md), [marginal result](../../latent-weight-exchangeable-le-marginal.md) and [lumping result](../../latent-weight-exchangeable-le-map-comp.md) are in Theorem 3.2, Corollary 3.3, Theorem 3.4 and Corollary 3.5, and Theorem 3.6, respectively. The extendability conclusion for a marginal assumes $\lambda_{\mathcal E}(P)=\lambda_{\mathcal E}(P_I)>0$. See [Asymptotics of the plug-in exchangeable weight](../../latent-weight-empirical-distribution-asy.md) for the limit law and the unique-minimizer case (Theorem 4.1 and Corollaries 4.2 and 4.5).

## Sources

- A. Pearson, M. E. Lladser, "On Contamination of Symbolic Datasets", arXiv:2002.05592 (2020), Section 2 (Definition 2.1, Theorems 2.2 and 2.3), Section 3 (Theorem 3.2, Corollary 3.3, Theorem 3.4, Corollary 3.5, Theorem 3.6), Section 4 (Theorem 4.1, Corollaries 4.2 and 4.5), Section 5 (DNA methylation analysis), <https://doi.org/10.48550/arXiv.2002.05592>.
