# Intensity

The intensity of candidate $k$ at event $j$: $\lambda_{jk} = \lambda_0(t_j)\,w_{jk}$, the
baseline $\lambda_0$ at the event time $t_j$ times the invasion weight $w_{jk}$. Every candidate
uses the baseline at $t_j$ and the locations infected before $t_j$, whatever its own onset
time. Charu et al. write this intensity only for city $j$ at its own onset time,
$\lambda(t_j \mid H_{t_j}) = \lambda_0(t_j)\,w_{jj}$ with $\lambda_0$ the baseline hazard, and take
the risk-set terms of $P_j$ at $t_k$ with history $H_{t_k}$; here every candidate is taken at
$t_j$.
