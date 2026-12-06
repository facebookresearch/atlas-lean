# Invasion Weight

The baseline-free invasion weight of candidate $k$ at event $j$: with $N_k$ the population
of $k$, $d_{ik}$ the connection weight from $i$ to $k$ and $e$ the connectivity exponent,

$$w_{jk} = N_k^{\mu}\,\frac{\sum_{i : t_i < t_j} d_{ik}^{e}}
{\left(\sum_{l \ne k} d_{kl}^{e}\right)^{\varepsilon}} + \rho.$$

The numerator uses incoming connections from the locations infected before $t_j$, and the
normalization uses outgoing connections. Outside their usual domains, $x/0 = 0$, $0^0 = 1$,
$0^y = 0$ for $y \ne 0$, and $x^y = |x|^y \cos(\pi y)$ for $x < 0$. The source takes
populations $N_k > 0$ and positive distances or flows $d_{ik}$.
