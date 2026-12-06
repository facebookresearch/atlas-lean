# Onset Probability

The conditional onset probability of candidate $k$ at event $j$:

$$P_{jk} = \frac{\lambda_{jk}}{\sum_{l : t_l \ge t_j} \lambda_{jl}},$$

the intensity of $k$ over the total intensity of the risk set $\{l : t_l \ge t_j\}$, with
$x/0 = 0$. For $k$ in the risk set it is a probability when $\rho \ge 0$, the populations, the
connection weights and the baseline are positive, the normalizations are positive and the
total risk-set intensity is positive. The source prints the denominator as
$\sum_{t_k \ge t_j} \lambda(t_k \mid H_{t_k})$,
with time and history at $t_k$; with that denominator $\lambda_0(t_j)$ cancels only when
$\lambda_0$ is constant, so the source's claim that the baseline need not be estimated fails
for it. Here every risk-set intensity is taken at $t_j$.
