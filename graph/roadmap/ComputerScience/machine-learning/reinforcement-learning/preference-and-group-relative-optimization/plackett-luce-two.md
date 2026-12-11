# The Plackett–Luce model for two responses is the Bradley–Terry model

Let $X$ be a type of
prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For a prompt $x$,
two responses $y_0, y_1$ (a family `y : Fin 2 → Y`) and either of their two rankings $\tau$, the
Plackett–Luce weight of $\tau$ (`plackettLuce`) is the Bradley–Terry preference
(`bradleyTerry`) of the response ranked first over the other:

$$p_r(\tau \mid y_0, y_1, x) = p_r(y_{\tau(0)} \succ y_{\tau(1)} \mid x).$$

For the identity ranking this is $p_r(y_0 \succ y_1 \mid x)$.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the supplementary material, the remark after equation (18).
