# Strong-selection invasion probability of a mutant pathogen strain

**Model.** Hosts immigrate at rate $\lambda n$, die naturally at rate $\delta$, and strain $i \in \{1, \dots, d\}$ is transmitted at rate $\beta_i S/N$ per infected host, kills its host at extra rate $\alpha_i$ (virulence) and is cleared at rate $\gamma_i$. If the initial densities converge, $(\bar S^{(n)}(0), \bar I^{(n)}_i(0), \bar N^{(n)}(0)) \to (S(0), I_i(0), N(0))$ as the scale $n \to \infty$, then the densities $(\bar S^{(n)}, \bar I^{(n)}_i, \bar N^{(n)})$ converge almost surely, uniformly on compact time intervals, to the solution with these initial data of

$$\dot S = \lambda - \Bigl(\sum_{i=1}^d \beta_i \frac{I_i}{N} + \delta\Bigr) S, \qquad \dot I_i = \Bigl(\beta_i \frac{S}{N} - (\delta + \alpha_i + \gamma_i)\Bigr) I_i, \qquad \dot N = \lambda - \delta N - \sum_{i=1}^d \alpha_i I_i .$$

Let $R_{0,i} = \beta_i/(\delta + \alpha_i + \gamma_i)$. If $R_{0,1} > R_{0,i}$ for all $i > 1$, $R_{0,1} > 1$ and $\delta > \alpha_1$, the single-strain endemic equilibrium of strain 1 is globally asymptotically stable from every initial state with $I_1(0) > 0$.

**Proposition (strong selection).** Take two strains, a resident strain 1 and a mutant strain 2, with $R_{0,2} > R_{0,1} > 1$ and $\delta > \alpha_2$, so that the conditions above hold for strain 2, the fitter of the two. Write $S^{(n)}(t)$, $I^{(n)}_i(t)$ and $N^{(n)}(t)$ for the numbers of susceptible hosts, of hosts infected with strain $i$ and of all hosts at time $t$, each density being its count divided by $n$, and $\bar E^{(n)}(t) = (\bar S^{(n)}(t), \bar I^{(n)}_1(t), \bar I^{(n)}_2(t), \bar N^{(n)}(t))$. Start the resident at its endemic equilibrium and the mutant in $k \geq 1$ copies: $(\bar S^{(n)}(0), \bar I^{(n)}_1(0), \bar N^{(n)}(0)) \to (S^{\star,1}, I^{\star,1}_1, N^{\star,1})$ and $I^{(n)}_2(0) = k$. Then there is $\varepsilon_0 > 0$ such that for every $\varepsilon$ with $0 < \varepsilon < \varepsilon_0$

$$\lim_{n \to \infty} \mathbb{P}\Bigl\{I^{(n)}_1(t) = 0 \ \text{ and } \ \bigl\|\bar{E}^{(n)}(t) - E^{\star,2}\bigr\| < \varepsilon \ \text{ for some } t < \infty\Bigr\} = 1 - \Bigl(\frac{R_{0,1}}{R_{0,2}}\Bigr)^{k},$$

where $\|\cdot\|$ is a norm on $\mathbb{R}^4$ and $E^{\star,i} = (S^{\star,i}, I^{\star,i}_1, I^{\star,i}_2, N^{\star,i})$ is the state in which strain $i$ alone is endemic, with densities

$$S^{\star,i} = \frac{\lambda}{\delta R_{0,i}}\Bigl(1 - \frac{\alpha_i (R_{0,i} - 1)}{\beta_i - \alpha_i}\Bigr), \qquad I^{\star,i}_i = \frac{\lambda (R_{0,i} - 1)}{\beta_i - \alpha_i}, \qquad I^{\star,i}_j = 0 \ (j \neq i), \qquad N^{\star,i} = R_{0,i} S^{\star,i},$$

the fixed point of the system above with strain $i$ alone (the source prints $S^{\star,i}$ with $\alpha_1$ and $\beta_1$ in place of $\alpha_i$ and $\beta_i$).

## Remarks

The source's claims beyond the statement above. For two strains with $R_{0,2} > R_{0,1}$: "[Macroscopic initial frequencies] If $\bar{I}^{(n)}_{2}(0) \to I_{2}(0) > 0$, then strain $1$ will go extinct with high probability." (Supplementary Proposition 5(i)). "Consider a single individual infected with strain 2 entering a population where strain 1 is endemic but not necessarily at equilibrium. Then, as $n \to \infty$, the probability strain 2 dies out is $q = \frac{J}{1+J}$", where $J = \int_{0}^{\infty} \exp\bigl(-\int_{0}^{s} [\beta_{2} \frac{S(u)}{N(u)} - (\delta+\alpha_{2}+\gamma_{2})]\, du\bigr) (\delta+\alpha_{2}+\gamma_{2})\, ds$ along the deterministic trajectory of the resident, and "if strain 2 is initially in $k$ copies, the probability strain 2 fixes is asymptotic to $1-q^{k}$" (arXiv:1711.09795v1, Supplementary Corollary 1). "Set $\Lambda := \beta_{2} \left(\frac{1}{R_{0,1}} -\frac{1}{R_{0,2}}\right)$. Then the expansion of the invasion probability $1-q$ in the initial deviation $\varepsilon$ to endemic equilibrium of strain 1 is given by $1- q = 1 - \frac{R_{0,1}}{R_{0,2}} - \varepsilon \left(1 - \frac{R_{0,1}}{R_{0,2}}\right)^{2} K \left(R_{0,1} \Lambda s(0) - \Lambda n(0)-(\beta_{1}-\alpha_{1}) i_1(0)\right) + O(\varepsilon^{2})$", for an explicit constant $K$, where the resident starts at $S(0) = S^{\star,1} + \varepsilon s(0)$, $I_1(0) = I^{\star,1}_1 + \varepsilon i_1(0)$, $N(0) = N^{\star,1} + \varepsilon n(0)$ and one mutant host enters (arXiv:1711.09795v1, Supplementary Proposition 6). These two claims are quoted from the arXiv version, an unrefereed preprint.

The source prints Proposition 5(ii) "for any $\varepsilon > 0$"; its proof (Supplementary §7.2.2, numbering as in arXiv:1711.09795v1) fixes $\varepsilon$ small, and the statement above takes $\varepsilon$ small. The source argues its Corollary 1 "mutatis mutandis" from its proof of Proposition 5 and refers to Parsons (2012), a PhD thesis, for the details.

## Expansion

While the resident sits at its equilibrium, $S/N \approx 1/R_{0,1}$, so each mutant host transmits at rate $\beta_2/R_{0,1}$ and is removed at rate $\delta + \alpha_2 + \gamma_2$: a supercritical linear birth–death process whose extinction probability from $k$ ancestors is $(R_{0,1}/R_{0,2})^k$. Once the mutant reaches $\varepsilon n$ hosts the law of large numbers takes over and carries the system to the mutant's equilibrium, where the resident is in turn a subcritical birth–death process and dies out, so invasion implies replacement.

## Sources

- Todd Parsons, Amaury Lambert, Troy Day, Sylvain Gandon, "Pathogen evolution: slow and steady spreads the best", arXiv (2017). Main-text strong-selection fixation formula (Section "Results"); Supplementary Proposition 3, Definition 1, Proposition 4, Proposition 5, Theorem 1, Corollary 1, Proposition 6, Proposition 11. <https://doi.org/10.48550/arXiv.1711.09795> Published version: Journal of The Royal Society Interface 15 (2018) 20180135, <https://doi.org/10.1098/rsif.2018.0135>.
