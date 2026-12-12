# Partial likelihood of onset order under a gravity-type invasion hazard

Let $n$ locations have onset times $t_1, \dots, t_n$, populations $N_1, \dots, N_n$ and connection weights $d_{ik}$, all real numbers. A flag says whether $d$ is a distance or a mobility flow (such as commuters or air passengers). The remaining inputs are parameters $\theta = (\mu, \gamma, \varepsilon, \rho)$ and a baseline $\lambda_0 : \mathbb{R} \to \mathbb{R}$. The [connectivity exponent](connectivity-exponent.md) $e$ is $-\gamma$ for a distance and $\gamma$ for a mobility flow.

The [invasion weight](invasion-weight.md) of a candidate location $k$ at the onset of location $j$ is

$$w_{jk} = N_k^{\mu}\,\frac{\sum_{i:\, t_i < t_j} d_{ik}^{e}}{\big(\sum_{l \ne k} d_{kl}^{e}\big)^{\varepsilon}} + \rho .$$

Its [intensity](intensity.md) is $\lambda_{jk} = \lambda_0(t_j)\, w_{jk}$, with the baseline at the event time $t_j$ and the locations infected strictly before $t_j$, whatever the candidate's own onset time. Its [onset probability](onset-probability.md) is

$$P_{jk} = \frac{\lambda_{jk}}{\sum_{l:\, t_l \ge t_j} \lambda_{jl}},$$

the intensity of $k$ over the total intensity of the risk set $\{l : t_l \ge t_j\}$. The *partial log-likelihood* is the sum of the log probabilities of the observed onsets,

$$L_p(\theta) = \sum_{j=1}^{n} \log P_{jj} .$$

The definition takes all data as arbitrary reals, with these conventions:

- $x/0 = 0$;
- $\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$;
- $0^0 = 1$, $0^y = 0$ for $y \ne 0$, and $x^y = |x|^y\cos(\pi y)$ for $x < 0$.

$L_p$ is a finite log-likelihood only when the observed probabilities $P_{jj}$ are positive.

## Remarks

The source's claims beyond the statement above.

- The source prints the partial likelihood as "$P_j=\frac{\lambda(t_j\mid H_{t_j})}{\sum_{k:t_k\ge t_j}\lambda(t_k\mid H_{t_k})}$", introduced by "Adopting the notation of Diggle [22], the partial likelihood for city $j$ is given by". It writes of that denominator: "Notice that the sum in the denominator is over the risk-set at time $t_j$, the set of susceptible populations at time $t_j$. Therefore $P_j$ is the probability that city $j$ is infected at time $t_j$, as opposed to all other cities in the risk-set at time $t_j$."
- Of the baseline it says: "the time-varying baseline hazard, $\lambda_0(t_j)$, need not be estimated to obtain estimates of parameters of interest – $\mu$, $\gamma$, $\varepsilon$, $\rho$" (Materials and Methods, "Semi-parametric mechanistic model of the infectious process"). With every risk-set intensity taken at $t_j$, as above, [the positive baseline cancels from the onset probabilities, from $L_p$ and from its maximization](partial-likelihood-baseline-free.md).

## Sources

- V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen, B. T. Grenfell, C. Viboud, "Human mobility and the spatial transmission of influenza in the United States", PLoS Computational Biology 13 (2017) e1005382, Materials and Methods, "Semi-parametric mechanistic model of the infectious process", <https://doi.org/10.1371/journal.pcbi.1005382> (PMC5349690).
