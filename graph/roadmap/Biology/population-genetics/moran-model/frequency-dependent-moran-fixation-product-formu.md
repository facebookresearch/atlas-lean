# Fixation probability in a frequency-dependent Moran process

Let $N \ge 1$ be an integer. Consider a birth–death Markov chain on $\{0, 1, \dots, N\}$ with transition matrix $P$.
From state $i$ (the number of mutants), the chain moves up one with probability $\alpha_i$, down one with probability
$\beta_i$ and otherwise stays put. The endpoints are absorbing: $\alpha_0 = \beta_0 = \alpha_N = \beta_N = 0$.
For $1 \le i < N$, assume $\alpha_i > 0$, $\beta_i > 0$ and $\alpha_i + \beta_i \le 1$, and put $\gamma_i = \beta_i / \alpha_i$.

For every state $i$, the limit $x_i = \lim_{n \to \infty} P^n(i,N)$ exists and is the probability of reaching $N$ from $i$.
These probabilities satisfy $x_0 = 0$, $x_N = 1$ and
$x_{i+1} - x_i = \gamma_i (x_i - x_{i-1})$ for $1 \le i < N$.
The probability that a single mutant reaches fixation is

$$\rho = x_1 = \frac{1}{1 + \sum_{k=1}^{N-1} \prod_{i=1}^k \gamma_i}.$$

For $N = 1$ the sum is empty and $\rho = 1$.

In the Moran process, a parent chosen proportionally to fitness replaces a uniformly chosen individual with its offspring.
Let $f_i > 0$ and $g_i > 0$ be the fitnesses of mutants and residents, respectively, for $1 \le i < N$. The step probabilities

$$\alpha_i = \frac{i f_i}{i f_i + (N - i) g_i} \cdot \frac{N - i}{N}, \qquad
\beta_i = \frac{(N - i) g_i}{i f_i + (N - i) g_i} \cdot \frac{i}{N}$$

are positive at these states, sum to at most one and have ratio $\gamma_i = g_i / f_i$. In this case

$$\rho = \frac{1}{1 + \sum_{k=1}^{N-1} \prod_{i=1}^k \frac{g_i}{f_i}}.$$

For constant fitnesses $f_i = r > 0$ and $g_i = 1$, the two expressions agree with the Moran
[up-step](moran-up.md) and [down-step](moran-down.md) formulas for every natural number $i$
(with real subtraction and division by zero defined as zero; only $i \le N$ represents a state).
The [Moran fixation probability](moran-fixation.md) from one mutant is
$\rho = (1 - 1/r)/(1 - r^{-N})$ for $r \ne 1$ and $\rho = 1/N$ for $r = 1$.

## Sources

- M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg, "Emergence of cooperation and evolutionary stability in finite populations", Nature 428 (2004), 646–650, <https://doi.org/10.1038/nature02414>. The formula is derived in the linked proof.
