# Predation cross-covariance of Langevin closures

This page asks how the way predation is divided into demographic events affects the noise of the chemical Langevin approximation of a predator–prey model. It compares the predator–prey cross-covariance that three predation closures with the same drift produce.

**Setting.** Prey density $N$ and predator density $P$ on $D=(0,\infty)^2$ change through demographic events $k$ with intensities $f_k(x)$ and stoichiometric jumps $\nu_k\in\mathbb R^2$, in a system of size $\Omega$; here $x=(N,P)$. The diffusion (chemical Langevin) approximation has drift and covariance

$$b(x)=\sum_kf_k(x)\nu_k,\qquad a(x)=\frac1\Omega\sum_kf_k(x)\,\nu_k\nu_k^{\mathsf T},$$

so the drift sees only first stoichiometric moments while the covariance sees second moments. Predation has Holling type II intensity $f_{\rm pred}(x)=\frac{mNP}{1+N}$, where $m>0$ is the scaled predation (assimilation) parameter, and conversion efficiency $e\in(0,1]$. The predation contribution $a_{\rm pred}(x)=\frac1\Omega\sum_{k\ \text{predation}}f_k(x)\,\nu_k\nu_k^{\mathsf T}$ is the part of $a(x)$ that comes from the predation events, and $(\cdot)_{12}$ denotes its off-diagonal (prey–predator) entry. The three closures are:

- the Bernoulli-coupled closure $(B)$: each predation event removes one prey and, with probability $e$, adds one predator, that is, a jump $(-1,1)$ with intensity $e\,f_{\rm pred}(x)$ and a jump $(-1,0)$ with intensity $(1-e)\,f_{\rm pred}(x)$;
- the effective coupled closure $(\rm eff)$: one channel with jump $(-1,e)$ and intensity $f_{\rm pred}(x)$;
- the split-channel closure $(S)$: an independent prey-loss channel with jump $(-1,0)$ and intensity $f_{\rm pred}(x)$, and an independent predator-gain channel with jump $(0,1)$ and intensity $e\,f_{\rm pred}(x)$, which has the same drift.

**Proposition.** Let $x\in D$ and $e\in(0,1]$. The predation contribution to the off-diagonal covariance is
1. under the exact Bernoulli-coupled closure (each predation event removes one prey and, with probability $e$, adds one predator): $\big(a^{(B)}_{\rm pred}\big)_{12}=-\frac1\Omega\,e\,f_{\rm pred}(x)<0$;
2. under the effective coupled closure with jump $(-1,e)$: $\big(a^{(\rm eff)}_{\rm pred}\big)_{12}=-\frac1\Omega\,e\,f_{\rm pred}(x)<0$;
3. under the split-channel closure (independent prey-loss and predator-gain channels with the same drift): $\big(a^{(S)}_{\rm pred}\big)_{12}=0$.

Drift equivalence therefore does not imply covariance equivalence: the sign and presence of predator–prey cross-covariance is decided by whether prey loss and predator gain happen in the same event.

## Expansion

For the Bernoulli closure the jump is $(-1,1)$ with probability $e$ and $(-1,0)$ with probability $1-e$, so $\mathbb E[\nu_1\nu_2]=-e$; for the effective jump $(-1,e)$ the product is $-e$ deterministically; for split channels each jump has a zero coordinate, so every product $\nu_1\nu_2$ vanishes. A diagonal-noise model, as used when noise is added species by species to the Rosenzweig–MacArthur ODE, thus corresponds to the split-channel representation and discards a correlation that is a stoichiometric consequence of predation–conversion. The negative correlation tilts the fluctuation ellipses, which can change quantities sensitive to joint fluctuations such as extinction risk and the spread of predator–prey cycles.

## Sources

- J. Yu, L. S. Wang, "Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework with Cross-Covariance", *PLOS One* 21(5) (2026), e0350127, Proposition 5.1, <https://doi.org/10.1371/journal.pone.0350127> (preprint arXiv:2602.22489).
