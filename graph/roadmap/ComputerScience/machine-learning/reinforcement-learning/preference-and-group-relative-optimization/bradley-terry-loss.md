# Bradley–Terry negative log-likelihood of a comparison dataset

Let $X$ be a type of
prompts, $Y$ a type of responses, $r : X \times Y \to \mathbb{R}$ a reward and
$\mathcal{D} = \bigl((x^{(i)}, y_w^{(i)}, y_l^{(i)})\bigr)_{i=1}^{N}$ a dataset of $N \ge 1$
comparisons, not necessarily distinct, in each of which the response $y_w^{(i)}$ was preferred to
$y_l^{(i)}$ at the prompt $x^{(i)}$. The Bradley–Terry negative log-likelihood of $r$ on
$\mathcal{D}$ is

$$\mathcal{L}_R(r, \mathcal{D}) = -\frac{1}{N} \sum_{i=1}^{N}
  \log \sigma\bigl(r(x^{(i)}, y_w^{(i)}) - r(x^{(i)}, y_l^{(i)})\bigr),$$

that is, minus the average over the $N$ comparisons of $\log \sigma(r(x, y_w) - r(x, y_l))$,
where $\sigma(t) = 1/(1 + e^{-t})$ is the logistic function and $\log$ is the natural logarithm.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (2); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 2 (the empirical expectation over a dataset) and Section 3.1.1, equation (2), which writes the summand as $\log p(y_w \succ y_l \mid x)$ for the Bradley–Terry preference $p$.
