# The KL-regularized reward objective of an absolutely continuous policy

Let $X$ and $Y$
be finite types, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability
mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ and $\pi$
policies, maps assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$,
and $\beta$ a real number. Suppose that $\pi(\cdot \mid x)$ is absolutely continuous with respect
to $\pi_{\mathrm{ref}}(\cdot \mid x)$, as laws on $Y$, for every prompt $x$ with $\rho(x) > 0$.
Then the KL-regularized reward objective $J_\beta(\pi)$ (`objective`) is the real number

$$J_\beta(\pi) = \sum_{x \in X} \rho(x) \Bigl(\sum_{y \in Y} \pi(y \mid x)\, r(x, y)
  - \beta \sum_{y \in Y} \pi(y \mid x)
  \log \frac{\pi(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)}\Bigr),$$

where $\log$ is the natural logarithm, a term with $\pi(y \mid x) = 0$ is $0$ and a prompt with
$\rho(x) = 0$ contributes $0$.

## Sources

- M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 2 and Section 3.1.2, equation (3), which define the objective through these sums, writing $\tau$ for $\beta$.
