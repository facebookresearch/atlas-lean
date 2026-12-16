# Plackett–Luce weights sum to one over all rankings

Let $X$ be a type of prompts, $Y$ a
type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For every prompt $x$ and responses
$y_0, \dots, y_{K-1}$ (a family `y : Fin K → Y`), the Plackett–Luce weights (`plackettLuce`) of
the $K!$ rankings, the permutations $\tau$ of $\{0, \dots, K-1\}$, sum to one:

$$\sum_{\tau} p_r(\tau \mid y_0, \dots, y_{K-1}, x) = 1.$$

## Sources

- the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the supplementary material, equation (18), which gives it as the law of the ranking a user outputs. That appendix does not state the identity, which follows by induction on $K$, splitting the rankings by the response ranked first.
