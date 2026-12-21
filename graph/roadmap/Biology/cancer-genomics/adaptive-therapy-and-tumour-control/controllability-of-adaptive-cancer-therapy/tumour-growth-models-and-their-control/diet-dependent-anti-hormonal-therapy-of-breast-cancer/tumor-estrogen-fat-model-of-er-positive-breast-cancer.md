# Tumor–estrogen–fat model of ER-positive breast cancer

Let $T,E,F : \mathbb R \to \mathbb R$ denote tumor volume, intratumoral estrogen concentration and adjacent fat volume, respectively, with time measured in days. Fat supplies estrogen, which stimulates tumor growth, while the tumor consumes fat.

Fix six positive real parameters: the maximal growth rate $k_1$, the estrogen level $a_1$ at half-maximal growth, the inverse carrying capacity $m_1$, the estrogen production rate per unit of fat $r$, the estrogen washout rate $\mu$ and the fat consumption coefficient $\alpha$.

The triple $(T,E,F)$ is a **solution** if and only if at each $t \ge 0$ the following derivatives exist and satisfy

$$\frac{dT}{dt} = \frac{k_1E}{a_1 + E}\,T\,(1 - m_1T), \qquad \frac{dE}{dt} = rF - \mu E, \qquad \frac{dF}{dt} = -\alpha TF.$$

At $t=0$ these are right derivatives. Values at negative times are unrestricted. Division by zero gives zero, including when $E(t)=-a_1$. The definition neither fixes initial values nor requires them to be non-negative.

For the diet comparison, the initial fat volume $F(0)$ is the only input that varies with diet. For non-negative initial data, see [well-posedness and bounds](../../is-solution-spec.md) for existence, uniqueness on $[0,\infty)$, non-negativity, boundedness and the corrected tumor bound, including the case $T(0)>1/m_1$.

## Sources

- Source: `Domains.Biology.CancerGenomics.TumorEstrogenFat.Params` and `Domains.Biology.CancerGenomics.TumorEstrogenFat.IsSolution` (positive parameters and solution convention).
- T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque, *Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer is Diet-Dependent*, Bulletin of Mathematical Biology 86 (2024), 42, <https://doi.org/10.1007/s11538-023-01253-1> (not read; unverified).
- T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer is diet-dependent*, [arXiv:2301.10553](https://arxiv.org/abs/2301.10553) (2023), §2.2, system (2.1) (not read; unverified).
