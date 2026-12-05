# Immortal-time bias in naive time-fixed cohort analysis

Classifying subjects who survive long enough to initiate a null treatment as treated from baseline creates a strictly biased naive incidence rate ratio below one-half even when the true treatment effect is zero, whereas landmarking at a fixed time eliminates the bias.

**Theorem.** Consider a homogeneous Markov cohort starting at $t = 0$ in the untreated state where independent event time $T \sim \operatorname{Exp}(\lambda)$ ($\lambda > 0$) and treatment-initiation time $W \sim \operatorname{Exp}(\gamma)$ ($\gamma > 0$) occur with **zero treatment effect** (so the post-treatment hazard remains $\lambda$, and the true hazard ratio is $1$). Partition subjects by the future indicator $E = \{W < T\}$ into "ever-treated" ($E$) and "never-treated" ($E^c$), and define the naive time-fixed incidence rates (event probability divided by expected follow-up time from $t = 0$) in each group:

$$r_{\mathrm{trt}}^{\mathrm{naive}} := \frac{1}{\mathbb{E}[T \mid W < T]}, \qquad r_{\mathrm{untrt}}^{\mathrm{naive}} := \frac{1}{\mathbb{E}[T \mid T \le W]}.$$

**1. (Exact immortal-time distortion.)**

$$r_{\mathrm{trt}}^{\mathrm{naive}} = \frac{\lambda(\lambda + \gamma)}{2\lambda + \gamma} < \lambda < \lambda + \gamma = r_{\mathrm{untrt}}^{\mathrm{naive}},$$

giving a strictly downward-biased naive incidence rate ratio

$$\mathrm{IRR}^{\mathrm{naive}} = \frac{r_{\mathrm{trt}}^{\mathrm{naive}}}{r_{\mathrm{untrt}}^{\mathrm{naive}}} = \frac{\lambda}{2\lambda + \gamma} < \frac{1}{2}.$$

**2. (Elimination by landmarking.)** For any fixed landmark $s > 0$, conditioning on $T > s$ and comparing groups defined solely by the $\mathcal{F}_s$-measurable status $\{W \le s\}$ versus $\{W > s\}$ (as in [landmark conditional survival](landmark-conditional-survival-and-dynamic-prediction.md)) yields identical conditional survival and hazard ratio $1$:

$$\mathbb{P}(T > s + w \mid T > s, W \le s) = \mathbb{P}(T > s + w \mid T > s, W > s) = e^{-\lambda w}.$$

**Proof sketch.** Because $T \sim \operatorname{Exp}(\lambda)$ and $W \sim \operatorname{Exp}(\gamma)$ are independent, $M = \min(T, W) \sim \operatorname{Exp}(\lambda + \gamma)$ is independent of the event $\{W < T\}$. On $\{T \le W\}$, $T = M$, so $\mathbb{E}[T \mid T \le W] = 1/(\lambda + \gamma)$, giving $r_{\mathrm{untrt}}^{\mathrm{naive}} = \lambda + \gamma$. On $\{W < T\}$, $T = M + R$ where by memorylessness $R = T - W \mid (W < T) \sim \operatorname{Exp}(\lambda)$ independently of $M$; thus

$$\mathbb{E}[T \mid W < T] = \frac{1}{\lambda + \gamma} + \frac{1}{\lambda} = \frac{2\lambda + \gamma}{\lambda(\lambda + \gamma)},$$

whose reciprocal is $r_{\mathrm{trt}}^{\mathrm{naive}}$ from (1). Taking the ratio gives $\lambda/(2\lambda + \gamma) < 1/2$ because $\gamma > 0$. For (2), independence of $T$ and $W$ plus memorylessness of $\operatorname{Exp}(\lambda)$ gives conditional survival $e^{-\lambda w}$ in both landmark arms.

## Depends on

- [Landmark conditional survival and dynamic prediction](landmark-conditional-survival-and-dynamic-prediction.md)

## Proof depends on

- [Landmark conditional survival and dynamic prediction](landmark-conditional-survival-and-dynamic-prediction.md)

## Sources

- S. Suissa, "Immortal time bias in pharmacoepidemiology", *American Journal of Epidemiology* 167(4) (2008), 492–499 (person-time misclassification mechanism of immortal-time bias; the two-exponential closed form $\lambda/(2\lambda + \gamma)$ here is a self-contained specialization), <https://doi.org/10.1093/aje/kwm324>.
- J. Beyersmann, P. Gastmeier, M. Wolkewitz, and M. Schumacher, "An easy mathematical proof showed that time-dependent bias inevitably leads to biased effect estimation", *Journal of Clinical Epidemiology* 61(12) (2008), 1216–1221 (general proof of downward bias from time-dependent exposure misclassification), <https://doi.org/10.1016/j.jclinepi.2008.02.008>.
