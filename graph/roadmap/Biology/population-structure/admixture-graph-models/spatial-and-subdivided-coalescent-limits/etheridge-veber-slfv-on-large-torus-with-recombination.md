# Etheridge and Veber's genealogies of the spatial Lambda-Fleming-Viot process on a large torus with recombination

In the spatial $\Lambda$-Fleming-Viot model on a large torus with small and large events, the joint survival of two-locus coalescence times of individuals sampled far apart factorises when recombination is fast enough, and otherwise only after a sharp threshold.

On the torus $\mathbb T(L)$ of side $L$ in $\mathbb R^2$, small events occur at rate $dt \otimes dx$ with radius $R_s$ and impact $u_s$, and recombine the two loci with probability $r_L$; large events occur at rate $(\rho_LL^{2\alpha})^{-1}dt \otimes dx$ with radius $R_BL^\alpha$ and impact $u_B$, where $\alpha \in (0,1]$, $\rho_L \ge \log L$ increases with $L^{-2\alpha}\rho_L$ convergent, and $r_L \in (0,1]$ is nonincreasing. Two individuals $(A,B)$ and $(a,b)$ are sampled at separation $x_L$ with $\log|x_L|/\log L \to \beta \in (\alpha, 1]$, and $\tau^L_{Aa}$, $\tau^L_{Bb}$ are the coalescence times at the two loci; $\sigma^2 \gt 0$ is the limiting displacement variance of a lineage.

**Theorem (Etheridge and Véber, 2012).** If $\limsup_L \log\bigl(1 + \log\rho_L/(r_L\rho_L)\bigr)/(2\log L) \le \beta - \alpha$, then for $t \in [\beta,1]$ and for $t \gt 0$ respectively,

$$
\lim_{L \to \infty}P\bigl(\tau^L_{Aa} \wedge \tau^L_{Bb} \gt \rho_LL^{2(t-\alpha)}\bigr) = \Bigl(\frac{\beta - \alpha}{t - \alpha}\Bigr)^2, \qquad \lim_{L \to \infty}P\Bigl(\tau^L_{Aa} \wedge \tau^L_{Bb} \gt \frac{1-\alpha}{2\pi\sigma^2}\rho_LL^{2(1-\alpha)}\log L\,t\Bigr) = \Bigl(\frac{\beta-\alpha}{1-\alpha}\Bigr)^2e^{-2t}.
$$

These are the squares of the single-locus limits $(\beta-\alpha)/(t-\alpha)$ and $((\beta-\alpha)/(1-\alpha))e^{-t}$, which are the values for independent coalescence times. The source describes this regime as asymptotic independence and indicates in its Remark 1.7, leaving the details to the reader, how probabilities of $\{\tau^L_{Aa} \gt \rho_LL^{2(t-\alpha)},\ \tau^L_{Bb} \gt \rho_LL^{2(t'-\alpha)}\}$ with $t \lt t'$ follow from the Markov property; only the diagonal statements are claimed here. If instead the same ratio converges to $\gamma - \alpha$ with $\gamma \in (\beta,1)$, the first limit is $(\beta-\alpha)/(t-\alpha)$ for $t \in [\beta,\gamma]$ (complete correlation) and $(\beta-\alpha)(\gamma-\alpha)^2/((\gamma-\alpha)(t-\alpha)^2)$ for $t \in (\gamma,1]$, and the second is $(\beta-\alpha)(\gamma-\alpha)^2e^{-2t}/((\gamma-\alpha)(1-\alpha)^2)$: a sharp transition from complete correlation to the product form at time $\rho_LL^{2(\gamma-\alpha)}$.

## Depends on

- [Genealogies of samples from a large torus](../../../coalescent-theory/structured-coalescent/large-space-genealogical-limits.md)
- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)

## Proof depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [Rate matrix of the two-locus coalescent](../../../coalescent-theory/two-locus-coalescent/two-locus-rate.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The two-locus spatial $\Lambda$-Fleming-Viot model with small and large events and its genealogy as a process of marked partitions of $\{A,a,B,b\}$.
2. Single-locus coalescence asymptotics driven by large events, and effective recombination on the time scale $\rho_L(1 + \log\rho_L/(r_L\rho_L))$.
3. Comparison of the coalescence and effective-recombination time scales, giving decorrelation under the first condition and the threshold $\rho_LL^{2(\gamma-\alpha)}$ under the second.

## Sources

- [Etheridge and Véber, *The spatial Lambda-Fleming–Viot process on a large torus: Genealogies in the presence of recombination*, The Annals of Applied Probability (2012)](https://doi.org/10.1214/12-AAP842)
