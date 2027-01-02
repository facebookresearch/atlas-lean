# Beta-coalescents, stable trees and frequency spectra of large samples

Berestycki, Berestycki and Schweinsberg (2007) embed the $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent, $1 < \alpha < 2$, in continuous stable random trees, using a result of Birkner et al. and a construction of the Donnelly–Kurtz lookdown process from continuous random trees, and derive small-time and large-sample results. For mutations at rate $\theta$ on the genealogy of a sample of size $n$, let $M_k(n)$ be the number of mutations carried by exactly $k$ sampled individuals (infinite sites) and $N_k(n)$ the number of allelic types carried by exactly $k$ individuals (infinite alleles). Their Theorem 9 gives, for each fixed $k$, as $n \to \infty$,

$$n^{\alpha - 2} M_k(n) \to \theta\alpha(\alpha - 1)^2 \frac{\Gamma(k + \alpha - 2)}{k!}, \qquad n^{\alpha - 2} N_k(n) \to \theta\alpha(\alpha - 1)^2 \frac{\Gamma(k + \alpha - 2)}{k!}$$

in probability, and the total number of mutations and the total branch length $L_n$ satisfy $n^{\alpha - 2}M(n) \to \theta\alpha(\alpha - 1)\Gamma(\alpha)/(2 - \alpha)$ (equation (9), in Remark 10) and $n^{\alpha - 2}L_n \to \alpha(\alpha - 1)\Gamma(\alpha)/(2 - \alpha)$ (Theorem 1.9 of Berestycki, Berestycki and Schweinsberg 2008, as recalled in the proof of Theorem 9), both in probability; so these quantities grow like $n^{2 - \alpha}$. The proof approximates the coalescent at small times by a continuous-time Galton–Watson process with exponential lifetimes and offspring law $P(\chi = k) = \alpha\Gamma(k - \alpha)/(k!\,\Gamma(2 - \alpha))$, $k \ge 2$ (equation (10)). For finite samples, Birkner, Blath and Eldon (2013) derive recursions for the expected value, variance and covariance of the site-frequency spectrum under a general $\Lambda$-coalescent, extending Fu's results for Kingman's coalescent.

## Depends on


- [The Beta-coalescent measure on the unit interval](beta-lambda.md)
- [The Λ-coalescent on the natural numbers](../speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Total branch length of a finite Beta-coalescent genealogy](total-beta-coalescent-branch-length.md)

## Expansion

1. Construct the lookdown process from the continuous stable tree and identify the partitions given by nested excursions with its ancestral partitions. Finite-level local finiteness and the time-changed stable branching genealogy provide inputs, not the tree embedding itself.
2. Relate the stable reduced tree to the Galton–Watson process with offspring law (10), including the time change that yields the small-time coalescent approximation. The process definition alone does not establish this approximation.
3. Establish the $n^{2-\alpha}$ limits for total branch length (Theorem 1.9 of Berestycki, Berestycki and Schweinsberg, 2008) and for the total number of mutations (equation (9) of their 2007 paper). The branch length page defines the quantity but does not give its limit.
4. Establish both fixed-$k$ limits of Theorem 9: transfer the marked Galton–Watson family count asymptotics to the coalescent site-frequency spectrum and justify the corresponding limit for the infinite-alleles spectrum.
5. State separately the Birkner, Blath and Eldon recursions for the expectation, variance, and covariance of the finite-sample site-frequency spectrum under a general $\Lambda$-coalescent.

## Proof depends on

- [Local finiteness of lookdown events on finitely many levels](local-finiteness-of-lookdown-events.md)
- [The Galton–Watson process with the stable reduced-tree offspring law](stable-tree-galton-watson-process.md)
- [Mutation family counts in the Galton–Watson tree](marked-galton-watson-family-count.md)
- [The genealogy of α-stable branching is a time-changed Beta-coalescent](../../partition-valued-kingman-coalescent/alpha-stable-csbp-genealogy-is-a-time-changed-be.md)

## Sources

- J. Berestycki, N. Berestycki and J. Schweinsberg, Beta-coalescents and continuous stable random trees, Ann. Probab. 35 (2007), 1835–1887, abstract, Theorem 9, Remark 10 (equations (9), (10)) and Section 6. <https://doi.org/10.1214/009117906000001114>
- J. Berestycki, N. Berestycki and J. Schweinsberg, Small-time behavior of beta coalescents, Ann. Inst. Henri Poincaré Probab. Stat. 44 (2008), 214–238, Theorem 1.9. <https://doi.org/10.1214/07-AIHP103>
- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053, abstract. <https://doi.org/10.1534/genetics.113.156612>
