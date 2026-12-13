# Plackett–Luce ranking model

Let $X$ be a type of prompts, $Y$ a type of responses and
$r : X \times Y \to \mathbb{R}$ a reward. The Plackett–Luce model with reward $r$ assigns to a
prompt $x$, responses $y_0, \dots, y_{K-1}$ (a family `y : Fin K → Y`) and a ranking given by a
permutation $\tau$ of $\{0, \dots, K-1\}$ (`Equiv.Perm (Fin K)`), with $y_{\tau(0)}$ ranked first,
the weight

$$p_r(\tau \mid y_0, \dots, y_{K-1}, x) = \prod_{k=0}^{K-1}
  \frac{e^{r(x, y_{\tau(k)})}}{\sum_{j=k}^{K-1} e^{r(x, y_{\tau(j)})}}.$$

Positions are numbered from $0$, as in `Fin K`: the source's $y_1, \dots, y_K$ and
$\tau(1), \dots, \tau(K)$ are $y_0, \dots, y_{K-1}$ and $\tau(0), \dots, \tau(K-1)$ here. For
$K = 0$ the product is empty and the weight is $1$.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the supplementary material, equation (18).
