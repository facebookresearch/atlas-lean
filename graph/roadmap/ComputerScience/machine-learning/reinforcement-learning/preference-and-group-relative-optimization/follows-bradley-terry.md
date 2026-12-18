# Preferences that follow the Bradley–Terry model

Let $X$ be a type of prompts and $Y$ a
type of responses. A preference $p : X \to Y \to Y \to \mathbb{R}$, whose value $p(x, y_1, y_2)$
stands for the preference $p(y_1 \succ y_2 \mid x)$ of $y_1$ over $y_2$ at the prompt $x$, follows
the Bradley–Terry model if there is a latent reward $r^* : X \times Y \to \mathbb{R}$ with

$$p(x, y_1, y_2) = \frac{e^{r^*(x,y_1)}}{e^{r^*(x,y_1)} + e^{r^*(x,y_2)}}$$

for every prompt $x$ and responses $y_1, y_2$.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, in which a reward $r^*$ that is not observed underlies the preferences, and equation (1) gives their law $p^*$ under the Bradley–Terry model; M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 4.1, Proposition 1, without the prompt.
