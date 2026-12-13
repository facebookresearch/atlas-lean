# Bradley–Terry preference model

Let $X$ be a type of prompts, $Y$ a type of responses and
$r : X \times Y \to \mathbb{R}$ a reward. The Bradley–Terry model with reward $r$ assigns to a
prompt $x$ and responses $y_1, y_2$ the preference of $y_1$ over $y_2$

$$p_r(y_1 \succ y_2 \mid x) = \frac{e^{r(x,y_1)}}{e^{r(x,y_1)} + e^{r(x,y_2)}}.$$

## Remarks

The source's claims beyond the statement above. That the Bradley–Terry model "depends only on the difference of rewards between two completions" (Rafailov and coauthors, Section 4, p. 4) is stated by [Bradley–Terry preferences as a logistic function of the reward difference](../bradley-terry-eq-sigmoid.md). Gheshlaghi Azar and coauthors write: "Consider the simple example where we have two actions $y$ and $y'$ such that $p^*(y \succ y') = 1$, i.e., $y$ is always preferred to $y'$. Then the Bradley-Terry model would require that $(r(y) - r(y')) \to +\infty$ to satisfy (1)." (Section 4.2).

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Section 3, equation (1), and Section 4 (p. 4). [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
- M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, Proceedings of the 27th International Conference on Artificial Intelligence and Statistics (AISTATS 2024), PMLR 238, Section 3.1.1, equation (1), and Section 4.2. [publisher page](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html)
