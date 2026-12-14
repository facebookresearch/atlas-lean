# Fixation probability in a frequency-dependent Moran process

Let $N$ be a positive integer. All transition and fixation probabilities below are real numbers.

1. Let $\alpha_0, \dots, \alpha_N$ and $\beta_0, \dots, \beta_N$ be real numbers with $\alpha_i > 0$, $\beta_i > 0$ and $\alpha_i + \beta_i \le 1$ for $1 \le i \le N - 1$, and $\alpha_0 = \beta_0 = \alpha_N = \beta_N = 0$. Consider the birth–death Markov chain on $\{0, 1, \dots, N\}$ that from state $i$ (the number of mutants) moves up with probability $\alpha_i$, down with probability $\beta_i$, and otherwise stays, so that $0$ and $N$ absorb, and let $\gamma_i = \beta_i / \alpha_i$ for $1\le i<N$. Then the probability that the chain started at $1$ reaches $N$, the limit of the $n$-step transition probability from $1$ to $N$ as $n \to \infty$, is

    $$\rho = \frac{1}{1 + \sum_{k=1}^{N-1} \prod_{i=1}^k \gamma_i} .$$

    For $N=1$ the sum is empty and the starting state is already fixed, so $\rho=1$.

2. For every state $i$ the probability $x_i$ that the chain started at $i$ reaches $N$, defined by the same limit, exists, $x_0 = 0$, $x_N = 1$, and $x_{i+1} - x_i = \gamma_i (x_i - x_{i-1})$ for $1 \le i \le N - 1$.

3. In the Moran process with positive frequency-dependent fitnesses $f_i$ of mutants and $g_i$ of residents in state $i$, $1 \le i \le N - 1$ (one birth proportional to fitness, then one uniform death), the probabilities of raising and lowering the number of mutants are $\alpha_i = \frac{i f_i}{i f_i + (N - i) g_i} \cdot \frac{N - i}{N}$ and $\beta_i = \frac{(N - i) g_i}{i f_i + (N - i) g_i} \cdot \frac iN$, with $\alpha_0 = \beta_0 = \alpha_N = \beta_N = 0$. For $1\le i<N$ these probabilities satisfy $\alpha_i>0$, $\beta_i>0$, $\alpha_i+\beta_i\le1$ and $\gamma_i=g_i/f_i$. Thus a single mutant reaches fixation with probability $1/\bigl(1+\sum_{k=1}^{N-1}\prod_{i=1}^{k}(g_i/f_i)\bigr)$.

4. For constant relative fitness $f_i = r$, $g_i = 1$ with $r > 0$, these are the [transition probabilities](../../../Probability/markov-chains/birth-death-processes/prob.md) of the Moran process with mutant fitness $r$, and a single mutant reaches fixation with the [Moran fixation probability](moran-fixation.md) from one mutant: $\rho = (1 - 1/r)/(1 - r^{-N})$ for $r \ne 1$, and $\rho = 1/N$ for $r = 1$.

## Sources

- M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg, "Emergence of cooperation and evolutionary stability in finite populations", Nature 428 (2004), 646–650, <https://doi.org/10.1038/nature02414>. The formula is derived here.
