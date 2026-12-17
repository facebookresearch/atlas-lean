# Bradley–Terry preferences as a logistic function of the reward difference

Let $X$ be a
type of prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For every
prompt $x$ and responses $y_1, y_2$, the Bradley–Terry preference (`bradleyTerry`) is the logistic
function $\sigma(t) = 1/(1 + e^{-t})$ (`Real.sigmoid`) of the reward difference:

$$p_r(y_1 \succ y_2 \mid x) = \frac{e^{r(x,y_1)}}{e^{r(x,y_1)} + e^{r(x,y_2)}}
  = \sigma\bigl(r(x,y_1) - r(x,y_2)\bigr).$$

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (1), and Section 4, which notes that the model depends only on the reward difference, $p^*(y_1 \succ y_2 \mid x) = \sigma(r^*(x, y_1) - r^*(x, y_2))$; M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 3.1.1, equation (1).
