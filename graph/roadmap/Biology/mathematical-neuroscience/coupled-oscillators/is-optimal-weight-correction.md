# Optimal weight corrections

For a matrix `B`, phase differences `x`, a target `w` and
current weights `δ`, a correction `α` is optimal when $B D(x) (\delta + \alpha) = w$,
$\delta + \alpha \ge 0$, and $\sum_e \alpha_e^2 \le \sum_e \beta_e^2$ for every $\beta$ with
$B D(x) (\delta + \beta) = w$ and $\delta + \beta \ge 0$, where $D(x)$ is the sine matrix
(`phaseSineMatrix`).

## Sources

- introduced here, for the minimizers of Problem (11) of T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Optimal interventions for desired functional patterns", which is stated there as minimizing $\|\alpha\|_2$ subject to $B D(x) (\delta + \alpha) = \omega$ and $\delta + \alpha \ge 0$, for the oriented incidence matrix $B$ and the centered natural frequencies $\omega$.
