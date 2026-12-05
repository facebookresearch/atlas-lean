# Bradley–Terry preferences lie in the open interval (0, 1)

Let $X$ be a type of prompts,
$Y$ a type of responses and $p : X \to Y \to Y \to \mathbb{R}$ a preference that follows the
Bradley–Terry model (`FollowsBradleyTerry`). Then for every prompt $x$ and responses $y_1, y_2$,

$$0 < p(y_1 \succ y_2 \mid x) < 1.$$

## Sources

- the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (1). That section does not state the bounds, which hold as the preference is a ratio of positive exponentials.
