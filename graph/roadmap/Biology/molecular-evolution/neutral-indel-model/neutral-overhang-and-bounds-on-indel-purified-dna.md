# Neutral overhang and bounds on indel-purified DNA

**Model.** Indels in the neutral DNA on the two sides of a functional segment, treated as point events, are modelled by indicator sequences $X_0(n)$ and $X_1(n)$, $n = 0, 1, 2, \dots$, on a probability space: all the indicators are measurable and mutually independent, and each marks an indel with the same probability $\rho$, where $0 < \rho < 1$. Put $K = 1/\rho$. The [neutral distance](neutral-distance.md) $D_i$ is the number of sites from site $0$ up to and including the first indel of $X_i$.

**Proposition.**

1. *Isolated functional segments.* $D_0$, $D_1$ and $D_0 + D_1$ are integrable, $\mathbb{E}[D_0] = \mathbb{E}[D_1] = K$ and $\mathbb{E}[D_0 + D_1] = 2K$.
2. *Densely clustered functional segments.* For real numbers $T > 0$, $N > 0$, $L$ and $q$ with $0 < q < 1$, if $T = NL$ and $N = \rho(1 - q)T$, then $L = K/(1 - q)$, $K < L$,

$$qT = N(L - K),$$

and $(1 - q)T/N = K$.
3. *General clustering.* For every measurable real-valued $Z$ with $0 \le Z \le D_1$ almost surely, the [allocated overhang](allocated-overhang.md) $D_0 + Z$ is integrable and $K \le \mathbb{E}[D_0 + Z] \le 2K$.
4. *Bounds on indel-purified DNA.* Let $H_\ell \ge 0$ and $H^{AR}_\ell \ge 0$ ($\ell = 0, 1, 2, \dots$) be observed and ancestral-repeat length counts with $\sum_\ell H_\ell$, $\sum_\ell \ell H_\ell$, $\sum_\ell H^{AR}_\ell$ and $\sum_\ell \ell H^{AR}_\ell$ finite and with positive [ungapped masses](ungapped-mass.md) $M$ and $M_{AR}$; let $C > 0$, $C_{AR} > 0$, $0 < \rho_{AR} < 1$ and an integer cutoff $\ell_{\min} \ge 1$. Put $E_\ell = H_\ell - C(1 - \rho)^\ell$ and $A_\ell = (M/M_{AR})\,(H^{AR}_\ell - C_{AR}(1 - \rho_{AR})^\ell)$. Let $F_\ell$ be real numbers, $Z_\ell$ measurable real-valued functions with $0 \le Z_\ell \le D_1$ almost surely, and $c_\ell = \mathbb{E}[D_0 + Z_\ell]$. Assume that for every $\ell \ge \ell_{\min}$: $E_\ell = A_\ell = F_\ell = 0$ whenever $\ell < 2K$; $0 \le A_\ell \le E_\ell$; and $E_\ell - A_\ell \le F_\ell \le E_\ell$. Let $\sigma$ and $\sigma_{AR}$ be the [intergap excesses](intergap-excess.md) of $H$ (scale $C$, rate $\rho$) and of $H^{AR}$ (scale $C_{AR}$, rate $\rho_{AR}$) at cutoff $\ell_{\min}$, and $S = \sum_{\ell \ge \ell_{\min}} (H_\ell - C(1 - \rho)^\ell)$ and $S_{AR} = \sum_{\ell \ge \ell_{\min}} (H^{AR}_\ell - C_{AR}(1 - \rho_{AR})^\ell)$ their [excess counts](excess-count.md). Then the [purified mass](purified-mass.md) $P = \sum_{\ell \ge \ell_{\min}} F_\ell\,(\ell - c_\ell)$ converges, $P \ge 0$, and

$$\sigma - \sigma_{AR} - 2K\left(\frac{S}{M} - \frac{S_{AR}}{M_{AR}}\right) \le \frac{P}{M} \le \sigma - \frac{K S}{M}.$$

The upper bound is attained when $F_\ell = E_\ell$ and $Z_\ell = 0$ almost surely for every $\ell \ge \ell_{\min}$, and the lower bound when $F_\ell = E_\ell - A_\ell$ and $Z_\ell = D_1$ almost surely for every $\ell \ge \ell_{\min}$.

## Remarks

The source's claims beyond the statement above. The observations are accounted for if the human genome contains between 78.8 ± 0.6 Mb and 100.0 ± 0.8 Mb (2.56%–3.25%) that has been subject to indel-purifying selection ever since humans and mice split (Lunter, Ponting and Hein 2006, Introduction).

## Sources

- Lunter G, Ponting CP, Hein J, "Genome-wide identification of human functional DNA using a neutral indel model" (2006), Results, "Bounds on Selection", and Materials and Methods, "Contribution of neutral sites to long IGS", <https://doi.org/10.1371/journal.pcbi.0020005>, PMCID PMC1326222.
