# Moran process with environment-dependent fitness

A population of fixed size $N$ occupies $N$ sites, split into $m$ environments; environment $i$ holds $N_i \ge 1$ sites, with $\sum_{i=1}^m N_i = N$. Each individual is of type $A$ (mutant) or $B$ (resident). An $A$ individual on a site of environment $i$ has reproductive rate $a_i > 0$, and a $B$ individual there has rate $b_i > 0$. In each time step one individual is chosen to reproduce with probability proportional to its rate, and its offspring replaces an individual chosen uniformly at random. The offspring takes the rate of its type in the environment of the site it lands on, not that of its parent.

Write $E = (N_i, a_i, b_i)_{i=1}^m$ for the environment, and $E' = (N_i, b_i, a_i)_{i=1}^m$ for the environment with the rates of the two types exchanged. Its mass functions are

$$f_N(a) = \sum_{i:\,a_i = a} \frac{N_i}{N}, \qquad g_N(b) = \sum_{i:\,b_i = b} \frac{N_i}{N},$$

with means $\bar a = \frac1N\sum_i N_i a_i$ and $\bar b = \frac1N\sum_i N_i b_i$. Let $\rho_{e_i,A}(E)$ be the probability that $A$ takes over when a single $A$ starts in environment $i$ and all others are $B$, and let

$$\rho_A^N(E) = \frac1N \sum_{i=1}^m N_i\, \rho_{e_i,A}(E)$$

be the fixation probability of a uniformly placed mutant. $A$ is *neutral* relative to $B$ when $\rho_A^N(E) = \rho_A^N(E')$, that is, when a single $A$ in a $B$ population fixes as often as a single $B$ in an $A$ population.

- **Homogeneous case.** If $a_i = \bar a$ and $b_i = \bar b$ for all $i$, the process is the classical Moran process and $\rho_A^N = \dfrac{1 - \bar b/\bar a}{1 - (\bar b/\bar a)^N}$ for $\bar a \ne \bar b$ (and $1/N$ otherwise).
- **Two sites.** For $N = 2$ with one site in each of $m = 2$ environments,

$$\rho_A^2(E) = \frac12\left(\frac{a_1}{a_1 + b_2} + \frac{a_2}{a_2 + b_1}\right), \qquad \rho_A^2(E') = \frac12\left(\frac{b_1}{b_1 + a_2} + \frac{b_2}{b_2 + a_1}\right),$$

and neutrality holds iff $a_1 a_2 = b_1 b_2$. Equal mean rates, $a_1 + a_2 = b_1 + b_2$, are therefore not the neutrality condition in small populations.

## Remarks

**The source's claims beyond the statement above.**

Kaveh, McAvoy and Nowak write these fixation probabilities as $\rho_A^N(f_N, g_N)$ and $\rho_A^N(g_N, f_N)$, functions of the two mass functions (Section 2, Eq. (3)), although they are defined from the whole environment, which the mass functions do not determine (see the expansion). For the homogeneous case they state that $\rho_A^N(\bar a, \bar b) = \rho_A^N(\bar b, \bar a)$ if and only if $\bar a = \bar b$ (Section 2, after Eq. (2)); this fails for $N = 1$ (see the expansion).

## Depends on

- [Fixation probability of the Moran process](../moran-fixation.md)

## Proof depends on

- [Dirichlet equation for absorption probabilities](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)

## Expansion

With two sites the state changes only when the reproducing individual replaces the other one. Starting from a mutant on site 1 (rate $a_1$) and a resident on site 2 (rate $b_2$), the mutant wins the first effective event with probability $a_1/(a_1 + b_2)$, which ends the process; averaging over the two starting sites gives the formula. Subtracting the two fixation probabilities, $\frac{a_1 - b_2}{a_1 + b_2} + \frac{a_2 - b_1}{a_2 + b_1} = 0$ clears to $2(a_1 a_2 - b_1 b_2) = 0$. Already for $N = 3$ the neutrality condition is a high-degree polynomial identity in the rates (Eq. (2.5) of the source), which is why the large-population limit is the natural regime for analysis.

For $N = 1$ the single individual is the whole population, so $\rho_A^1 = 1$ for every pair of rates, and $A$ is neutral relative to $B$ whether or not $\bar a = \bar b$. The fixation probability is not a function of the mass functions: by the two-site formula, the environments $(a_1, b_1, a_2, b_2) = (1, 1, 3, 2)$ and $(1, 2, 3, 1)$ have the same mass functions ($f_2(1) = f_2(3) = \frac12$, $g_2(1) = g_2(2) = \frac12$) but $\rho_A^2 = \frac{13}{24}$ and $\frac{11}{20}$.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
