# SIR structured coalescent likelihood for serially sampled genealogies

Under the structured-coalescent approximation for an SIR epidemic, a serially sampled genealogy has the density of an inhomogeneous pure-death process with coalescent rate $\binom{l(t)}{2}\, 2\beta(t)S(t)/I(t)$. With piecewise constant trajectories its integrals have closed forms, and replacing $S$ by $N$ and $\beta$ by a positive constant gives Kingman's coalescent.

**Setting.** Fix a population size $N > 0$. The SIR Markov jump process for $X(t) = (S(t), I(t))$ has [jump intensities](sir-jump-rate.md) $\beta(t) S I$ for an infection $(S, I) \to (S-1, I+1)$ when $S > 0$ and $\gamma(t) I$ for a removal $I \to I-1$ when $I > 0$. A [serially sampled genealogy](serial-genealogy.md) $\mathbf{g}$ has $n \ge 2$ sequences sampled at times $s_1 < \dots < s_m$ and coalescent times $c_1 < \dots < c_{n-1}$, with $c_1 < s_1$ and no coalescent time equal to a sampling time; set $c_n := s_m$. Its lineage count is $l(t)$. Each interval $[c_{k-1}, c_k]$, $2 \le k \le n$, is cut at the sampling times strictly inside it into pieces $\mathcal{I}_{0,k}, \dots, \mathcal{I}_{i_k-1,k}$, on whose interiors $l$ equals $l_{i,k}$. Fix a time grid $c_1 = t_0 < t_1 < \dots < t_J = c_n$ with $J > 0$. The [coalescent rate](coalescent-rate.md) is $\lambda(t) = \binom{l(t)}{2}$ times the [pair intensity](pair-rate.md), twice the infection intensity divided by $I(t)^2$.

**Theorem.** Take a family of trajectories $S, I$ (counts) and rates $\beta, \gamma$ such that, for every $t \in [c_1, c_n]$, $S(t) + I(t) \le N$, $I(t) > 0$, $\beta(t) \ge 0$ and $\gamma(t) \ge 0$, and $S, I, \beta, \gamma$ are constant on each cell $[t_j, t_{j+1})$. For each $2 \le k \le n$, let $q_k$ be the [no-event survival](is-pure-death-survival.md) on $[c_{k-1}, c_k]$: $q_k$ is continuous there, $\lambda q_k$ is integrable, and $q_k(t) = 1 - \int_{c_{k-1}}^{t} \lambda(u) q_k(u)\, du$. Suppose the genealogy density is $C \prod_{k=2}^{n} \lambda(c_{k-1})\, q_k(c_k)$ (the [pure-death likelihood](pure-death-likelihood.md)) for one constant $C > 0$ that does not depend on the trajectory. Then:

1. for every $t \in [c_1, c_n]$, the infection and removal intensities at $(S(t), I(t))$ are $\beta(t)S(t)I(t)$ and $\gamma(t)I(t)$, and $\lambda(t) = \binom{l(t)}{2}\, 2\beta(t) S(t)/I(t)$;
2. for one constant $C' > 0$ that does not depend on the trajectory,

    $$ \Pr(\mathbf{g} \mid X, \theta) = C' \prod_{k=2}^{n} \binom{l(c_{k-1})}{2}\frac{2\beta(c_{k-1})S(c_{k-1})}{I(c_{k-1})}\, \exp\Big(-\sum_{i=0}^{i_k - 1} \int_{\mathcal{I}_{i,k}} \binom{l_{i,k}}{2}\frac{2\beta(u)S(u)}{I(u)}\, du\Big) ; $$

3. each of these integrals equals $\sum_{j < J} |\mathcal{I}_{i,k} \cap [t_j, t_{j+1}]| \cdot \binom{l_{i,k}}{2}\, 2\beta(t_j) S(t_j)/I(t_j)$, with the [overlap lengths](overlap-length.md) of the pieces and the grid cells;
4. for every constant $b > 0$ and every $t \in [c_1, c_n]$, $N_e(t) = I(t)/(2bN)$ is positive, and the coalescent rate with $S$ replaced by $N$ and $\beta$ by $b$ is Kingman's rate $\binom{l(t)}{2}/N_e(t)$.

## Remarks

The source's claims beyond the statement above. Tang, Dudas, Bedford and Minin (Section 2.1) state the density up to proportionality on a regular grid that extends beyond both $c_1$ and $s_m$, a wider grid than the one here. They recover Kingman's coalescent as an approximation, when $S(t)$ stays close to $N$ and the infection rate is constant, with $I(t)/(2\beta N)$ as the effective population size; item 4 is the formal substitution of $N$ and a positive constant.

## Expansion

Coalescences happen only through infection events, which join two lineages when both the infector and the infectee are ancestral; with $l$ lineages among $I$ infecteds this has probability about $\binom{l}{2}/\binom{I}{2}$ per infection, and multiplying by the incidence $\beta S I$ gives $\binom{l}{2}\,2\beta S/(I-1)$; the displayed rate additionally approximates $I-1$ by $I$ for large $I$. The finite pair denominator $\binom{I}{2}$ needs $I \ge 2$, and at $I = 2$ it gives twice the displayed value. Sampling events add lineages and censor waiting times, which is why each inter-coalescent interval is split at sampling times. Only coalescent times carry information about the dynamics in this likelihood; sampling times are treated as fixed.

## Sources

- Mingwei Tang, Gytis Dudas, Trevor Bedford, Vladimir N. Minin, "Fitting stochastic epidemic models to gene genealogies using linear noise approximation", The Annals of Applied Statistics 17 (2023), 1–22, <https://doi.org/10.1214/21-aoas1583>. Published version of arXiv:1902.08877, cited next; locators there refer to the arXiv version.
- M. Tang, G. Dudas, T. Bedford, V. N. Minin, "Fitting stochastic epidemic models to gene genealogies using linear noise approximation", arXiv:1902.08877 (2019), Section 2.1 (genealogy as data; coalescent rate and the structured coalescent likelihood for serially sampled genealogies). <https://doi.org/10.48550/arXiv.1902.08877>
