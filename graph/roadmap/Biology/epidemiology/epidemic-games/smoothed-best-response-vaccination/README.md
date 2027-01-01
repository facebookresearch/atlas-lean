# Smoothed best-response vaccination

Epidemic models in which susceptibles decide to vaccinate by a logit (smoothed best-response) rule applied to the payoff difference between the current force of infection and a perceived vaccine cost. The rationality parameter $k$ interpolates between indifferent choice ($k=0$) and the discontinuous best response ($k \to \infty$), and it enters the basic reproduction number through the vaccination rate at the disease-free state.

For the [SIRV model](field.md), item 1 of the [threshold theorems](sirv-logit-threshold-dynamics.md)
gives the identities and limits of the [logit response](vacc-prob.md). At a tie, the
payoff difference $W$ is zero and the vaccination probability is $1/2$ for every $k$,
including in the limit as $k\to\infty$.

Items 2–4 describe positive invariance and global attraction, identify the
[disease-free equilibrium](dfe.md) and compute the [basic reproduction number](r0.md)
$\mathcal R_0$ by the [next-generation method](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md).
Item 5 treats stability of the disease-free equilibrium on either side of the
[threshold](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
$\mathcal R_0=1$. Item 6 treats existence and stability of the endemic equilibrium
above that threshold. Item 7 describes how rationality and vaccination cost affect $\mathcal R_0$.

- [Parameters of the SIRV model with logit vaccination decisions](params.md)
- [Smoothed best response of the SIRV model with logit vaccination decisions](vacc-prob.md)
- [Vector field of the SIRV model with logit vaccination decisions](field.md)
- [Solutions of the SIRV model with logit vaccination decisions up to a time `T`](is-solution-on.md)
- [Forward solutions of the SIRV model with logit vaccination decisions](is-solution.md)
- [Disease-free state of the SIRV model with logit vaccination decisions](dfe.md)
- [Basic reproduction number of the SIRV model with logit vaccination decisions](r0.md)
- [Threshold theorems for the SIRV model with logit vaccination](sirv-logit-threshold-dynamics.md)

## Remarks

The source gives no sign for $\beta$ or $r$ in its model (Section 2); its Section 4 takes $\beta$ positive (it assumes $k$, $\alpha$, $\phi$ and $\beta$ all positive), and its proof of Theorem 2 takes $S_1^* = (A/d)^q (r+d)/\beta > 0$ and $R_1^* > 0$, which presuppose $\beta > 0$ and $r > 0$; for some $\beta < 0$ or $r < 0$ the source's Theorem 2 fails; see [A signed threshold above one without an endemic equilibrium](negative-recovery-without-endemic-equilibrium.md) and [Negative transmission separates the signed threshold from the spectral radius](negative-transmission-and-spectral-radius.md).

For its best-response model, systems (18) and (19), the source notes (Section 4) that $\lim_{k \to \infty} \mathcal{R}_0$ (Eq. (23)) is the basic reproduction number of system (19), which indicates that the epidemic cannot be wiped out entirely when everyone plays the best response, while under the smoothed best response the rate of vaccination stays positive when $0 < \beta I/N^q < \alpha$ and suitable $\phi$ and $k$ let the epidemic die out; and that when $\alpha = 0$ the smoothed best response does worse at controlling the epidemic than the best response (after Eq. (24)).

## Rate signs and the origin

- [Negative recovery breaks positive invariance in the logit SIRV model](negative-recovery-breaks-invariance.md)
- [A signed threshold above one without an endemic equilibrium](negative-recovery-without-endemic-equilibrium.md)
- [Instability of the disease-free state when recovery is below −d](instability-below-negative-death-rate.md)
- [Negative transmission separates the signed threshold from the spectral radius](negative-transmission-and-spectral-radius.md)
- [Continuous extension of logit SIRV incidence at the origin](incidence-at-the-origin.md)

## Sources

- F. Xu, R. Cressman, "Disease control through voluntary vaccination decisions based on the smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734, Equations (1)–(8), (23)–(24), Theorems 1 and 2 and the proof of Theorem 2, Section 4 (systems (18)–(19) and the discussion of $\mathcal{R}_0$ in $k$ and $\alpha$), <https://doi.org/10.1155/2014/825734>, PMCID PMC3947699.
