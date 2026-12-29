# Bradley–Terry preference model

Let $X$ be a type of prompts, $Y$ a type of responses and
$r : X \times Y \to \mathbb{R}$ a reward. The Bradley–Terry model with reward $r$ assigns to a
prompt $x$ and responses $y_1, y_2$ the preference of $y_1$ over $y_2$

$$p_r(y_1 \succ y_2 \mid x) = \frac{e^{r(x,y_1)}}{e^{r(x,y_1)} + e^{r(x,y_2)}}.$$

## Remarks

The source's claims beyond the statement above. Rafailov and coauthors note that the model sees two responses only through the
difference of their rewards (Section 4, p. 4); this is the result *Bradley–Terry preferences as a
logistic function of the reward difference*. Gheshlaghi Azar and coauthors remark that if a
response $y$ wins against a response $y'$ with probability $1$, that is $p^*(y \succ y') = 1$, the
model can fit this in their equation (1) only as $r(y) - r(y')$ grows to $+\infty$ (Section 4.2,
p. 4). The source states this without proof.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (1), Section 4, and Appendix A.2 of the supplementary material, equation (16); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, PMLR 238, Section 3.1.1, equation (1), and Section 4.2.
