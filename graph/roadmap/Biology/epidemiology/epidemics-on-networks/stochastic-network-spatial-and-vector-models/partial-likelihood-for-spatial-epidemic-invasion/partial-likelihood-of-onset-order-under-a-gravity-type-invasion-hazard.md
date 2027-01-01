# Partial likelihood of onset order under a gravity-type invasion hazard

Let $n$ locations have onset times $t_1, \dots, t_n$, populations $N_1, \dots, N_n$ and connection weights $d_{ik}$, all real numbers. A flag says whether $d$ is a distance or a mobility flow (such as commuters or air passengers). The remaining inputs are parameters $\theta = (\mu, \gamma, \varepsilon, \rho)$ and a baseline $\lambda_0 : \mathbb{R} \to \mathbb{R}$. The [connectivity exponent](connectivity-exponent.md) $e$ is $-\gamma$ for a distance and $\gamma$ for a mobility flow.

The [invasion weight](invasion-weight.md) of a candidate location $k$ at the onset of location $j$ is

$$w_{jk} = N_k^{\mu}\,\frac{\sum_{i:\, t_i < t_j} d_{ik}^{e}}{\big(\sum_{l \ne k} d_{kl}^{e}\big)^{\varepsilon}} + \rho .$$

Its [intensity](intensity.md) is $\lambda_{jk} = \lambda_0(t_j)\, w_{jk}$, with the baseline at the event time $t_j$ and the locations infected strictly before $t_j$, whatever the candidate's own onset time. Its *onset ratio*, the [onset probability](onset-probability.md) under the conditions below, is

$$P_{jk} = \frac{\lambda_{jk}}{\sum_{l:\, t_l \ge t_j} \lambda_{jl}},$$

the intensity of $k$ over the total intensity of the risk set $\{l : t_l \ge t_j\}$. The formula makes sense for every $k$. It is a probability on the risk set when the intensities there are nonnegative and have a positive sum. The *partial log-likelihood* is the sum of the logarithms of the observed ratios,

$$L_p(\theta) = \sum_{j=1}^{n} \log P_{jj} .$$

These formulas take all data as arbitrary reals, with these conventions:

- $x/0 = 0$;
- $\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$;
- $0^0 = 1$, $0^y = 0$ for $y \ne 0$, and $x^y = |x|^y\cos(\pi y)$ for $x < 0$.

$L_p$ is a finite statistical log-likelihood only when, for every $j$, the intensities on the risk set are nonnegative with a positive sum, so that the ratios are probabilities, and the observed term $P_{jj}$ is positive.

## Remarks

The source's claims beyond the statement above.

- The source prints the partial likelihood as $P_j=\frac{\lambda(t_j\mid H_{t_j})}{\sum_{k:t_k\ge t_j}\lambda(t_k\mid H_{t_k})}$, which it introduces as city $j$'s partial likelihood in the notation of Diggle [22]. By its account the denominator runs over the risk-set at time $t_j$, the populations still susceptible at $t_j$, so that $P_j$ gives the chance that, of the cities in that risk-set, it is city $j$ that is infected at $t_j$.
- Of the baseline it says that $\mu$, $\gamma$, $\varepsilon$ and $\rho$, the target parameters, can be estimated without estimating the time-varying baseline hazard $\lambda_0(t_j)$ (Materials and Methods, "Semi-parametric mechanistic model of the infectious process"). With every risk-set intensity taken at $t_j$, as above, [the positive baseline cancels from the onset probabilities, from $L_p$ and from its maximization](partial-likelihood-baseline-free.md).

## Sources

- V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen, B. T. Grenfell, C. Viboud, "Human mobility and the spatial transmission of influenza in the United States", PLoS Computational Biology 13 (2017) e1005382, Materials and Methods, "Semi-parametric mechanistic model of the infectious process", <https://doi.org/10.1371/journal.pcbi.1005382> (PMC5349690).
