# Race model inequality from the Fréchet–Hoeffding bounds

**Setting.** In a redundant-signals reaction-time experiment, $F_V$, $F_A$ and $F_{VA}$ denote the distribution functions of reaction time to a visual stimulus alone, an auditory stimulus alone, and both together. A **coupling** of $V$ and $A$ is a random pair $(\hat V,\hat A)$ on one probability space with $\hat V\overset d=V$ and $\hat A\overset d=A$.

**Race model.** Assume a coupling exists and the bimodal response is triggered by whichever channel finishes first:

$$F_{VA}(t)=\mathbb P(\hat V\le t\ \text{or}\ \hat A\le t).$$

**Theorem (race model inequality).** Under the race model, for all $t\ge0$,

$$\max\{F_V(t),F_A(t)\}\le F_{VA}(t)\le\min\{F_V(t)+F_A(t),\,1\}.$$

The upper bound is attained when $\hat V$ and $\hat A$ are countermonotone and the lower bound when they are comonotone.

## Sources

- Hans Colonius, "An invitation to coupling and copulas: With applications to multisensory modeling", *Journal of Mathematical Psychology* 74 (2016), 2–10, <https://doi.org/10.1016/j.jmp.2016.02.004>. Preprint version: arXiv:1511.05303 (2015), Section 3.1 (Theorems 12 and 14), Section 3.5 (Example 16) and Section 4 (Example 20), <https://doi.org/10.48550/arXiv.1511.05303>.
