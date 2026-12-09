# Fuzzy LMI sufficient condition for H-infinity noise filtering of oscillator synchronization

**Setting.** Let $N$ cells each carry a genetic oscillator with state $x_i \in \mathbb R^m$, coupled through a matrix $C = (c_{ij})$ (for example via a diffusing quorum-sensing autoinducer), with intrinsic noise driven by independent standard Wiener processes $w_i$ and extrinsic noise $v_i(t)$ entering through matrices $h_i$:

$$dx_i = \Big[f(x_i) + \sum_{j} c_{ij}\,g(x_j) + h_i v_i\Big]dt + \Big[f_W(x_i) + \sum_j c_{ij}\,g_W(x_j)\Big]dw_i .$$

**Error model (assumed).** Let $s(t)$ be the synchronized reference solution, $e_i = x_i - s$, and stack $e = (e_1, \dots, e_N)$, $v = (v_1,\dots,v_N)$, $w = (w_1,\dots,w_N)$. The page takes as its model of the synchronization error the stacked SDE

$$de = \big[\mathcal F(x,s) + (C\otimes I_m)\,\mathcal G(x,s) + \mathcal H v\big]dt + \Sigma(x,s)\,dw,$$

where $\mathcal F, \mathcal G$ stack the differences $f(x_i) - f(s)$, $g(x_i) - g(s)$, $\mathcal H = \mathrm{diag}(h_i - h_s)$ and $\Sigma = \mathcal F_W + (C\otimes I_m)\mathcal G_W$ collects the block-diagonal diffusion differences, $w$ being a standard Wiener process.

This stacked SDE is an assumption, not a consequence of the per-cell equations: there, row $i$ is driven by $dw_i$ alone, while $(C\otimes I_m)$ applied to block-diagonal coefficients mixes the drivers of different cells.

For a symmetric weighting matrix $R$ and a level $\rho > 0$, the error dynamics have **noise-filtering level $\rho$** if

$$\mathbb E\int_0^{t_f} e^{\top}Re\,dt \ \le\ \rho^2\,\mathbb E\int_0^{t_f} v^{\top}v\,dt \qquad\text{for all extrinsic noises } v \text{ and all } t_f.$$

**Fuzzy model.** The error dynamics are represented by a Takagi–Sugeno fuzzy interpolation of $L$ local linear stochastic systems with matrices $A_k, B_k, A_{Wk}, B_{Wk}$ ($k = 1, \dots, L$):

$$de = \sum_{k=1}^{L}\mu_k(z)\Big[\big((I_N\otimes A_k + C\otimes B_k)\,e + \mathcal H v\big)dt + (I_N\otimes A_{Wk} + C\otimes B_{Wk})\,e\,dw\Big],$$

where $\mu_k(z) = \mathrm{diag}(\mu_{k,1}(z_1), \dots, \mu_{k,N}(z_N))$ and, for each cell $i$, the fuzzy basis functions $\mu_{k,i}(z_i) \ge 0$ sum to $1$ over $k$. Following the source, any fuzzy approximation error is counted as part of the extrinsic noise $v$.

**Proposition.** If there is a symmetric positive definite matrix $P > 0$ satisfying, for $k = 1, \dots, L$, the linear matrix inequalities

$$\begin{bmatrix} R + P(I_N\otimes A_k + C\otimes B_k) + (I_N\otimes A_k + C\otimes B_k)^{\top}P + (I_N\otimes A_{Wk} + C\otimes B_{Wk})^{\top}P\,(I_N\otimes A_{Wk} + C\otimes B_{Wk}) & P\mathcal H \\ \mathcal H^{\top}P & -\rho^2 I \end{bmatrix} < 0,$$

then the error dynamics, represented by the fuzzy model, have noise-filtering level $\rho$: the influence of the extrinsic noise $v$ on the synchronization error is at most $\rho$ in the mean-energy sense, and the intrinsic kinetic parameter fluctuations are tolerated.

## Depends on

- [Hamilton–Jacobi sufficient condition for oscillator synchronization noise filtering](hamilton-jacobi-noise-filtering.md)

## Sources

- B.-S. Chen, C.-Y. Hsu, "Robust synchronization control scheme of a population of nonlinear stochastic synthetic genetic oscillators under intrinsic and extrinsic molecular noise via quorum sensing", BMC Systems Biology 6, 136 (2012), Eqs. (13), (14), (22) and (23), Proposition 2 (fuzzy LMI criterion), <https://doi.org/10.1186/1752-0509-6-136>.
