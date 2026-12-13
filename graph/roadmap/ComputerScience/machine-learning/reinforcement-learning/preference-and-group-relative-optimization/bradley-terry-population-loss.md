# Population Bradley–Terry loss

Let $X$ and $Y$ be finite types of prompts and responses
(nonempty, as they carry the probability mass functions below), $\rho$ a probability mass function
on $X$, the prompt distribution, $\mu$ the policy that generates the compared responses, a map
assigning to each prompt $x$ a probability mass function $\mu(\cdot \mid x)$ on $Y$,
$p : X \to Y \to Y \to \mathbb{R}$ preference weights, standing for the preference probabilities
$p^*(y \succ y' \mid x)$ (every real value is allowed), and $r : X \times Y \to \mathbb{R}$ a
reward. The population Bradley–Terry loss of $r$ is

$$\mathcal{L}_{\mathrm{BT}}(r) = -\sum_{x \in X} \rho(x) \sum_{y \in Y} \sum_{y' \in Y}
  \mu(y \mid x)\, \mu(y' \mid x)\, p(x, y, y') \log \sigma\bigl(r(x,y) - r(x,y')\bigr),$$

the expectation of $-p(x, y, y') \log \sigma(r(x,y) - r(x,y'))$ over a prompt $x \sim \rho$ and
two responses $y, y' \sim \mu(\cdot \mid x)$ drawn independently, where
$\sigma(t) = 1/(1 + e^{-t})$ is the logistic function (`Real.sigmoid`) and $\log$ is the natural
logarithm.

## Sources

- M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 2 (finite prompts and responses, two responses drawn independently from the behaviour policy $\mu$, and the expectation under a finite distribution as a sum) and Appendix B, Proposition 4.
