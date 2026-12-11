# Bradley–Terry preferences of the two orders sum to one

Let $X$ be a type of prompts, $Y$
a type of responses and $p : X \to Y \to Y \to \mathbb{R}$ a preference that follows the
Bradley–Terry model (`FollowsBradleyTerry`). Then for every prompt $x$ and responses $y_1, y_2$,

$$p(y_1 \succ y_2 \mid x) + p(y_2 \succ y_1 \mid x) = 1.$$

## Sources

- the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (1). That section does not state the identity, which holds as the two preferences share their denominator.
