# Dai-Singleton canonical classification of affine term structure models

Every admissible affine diffusion term-structure model with a fixed number of factors is observationally equivalent to a member of exactly one canonical family, indexed by how many factors drive conditional variances.

**Setting.** Under the pricing measure, an $N$-factor model has $\mathrm{d}Y_t=K(\Theta-Y_t)\,\mathrm{d}t+\Sigma\sqrt{S_t}\,\mathrm{d}W_t$, with $S_t$ diagonal, $(S_t)_{ii}=\alpha_i+\beta_i^\top Y_t$, and short rate $r_t=\delta_0+\delta_y^\top Y_t$. Use the full-rank diffusion and state-space admissibility conditions of Dai and Singleton, including a nonsingular $\Sigma$ and invariance of the state domain. Positivity of diagonal variance factors along one trajectory is not the admissibility condition for the canonical classification. Let $m=\operatorname{rank}(\beta_1,\dots,\beta_N)\in\{0,\dots,N\}$.

**Theorem (Dai and Singleton 2000).** An admissible model with variance rank $m$ is observationally equivalent, through an invertible affine change of state $Y\mapsto LY+\vartheta$ that leaves the short rate and all bond prices unchanged, to a model in the canonical family $\mathbb{A}_m(N)$:

$$
Y=(Y^B,Y^D)\in\mathbb{R}_{\ge0}^m\times\mathbb{R}^{N-m},\qquad \Sigma=I,\qquad (S_t)_{ii}=\begin{cases}Y_{i,t},&i\le m,\\ 1+\sum_{k\le m}\beta_{ik}Y_{k,t},&i>m,\end{cases}
$$

with $\beta_{ik}\ge0$, $K=\begin{pmatrix}K_{BB}&0\\K_{DB}&K_{DD}\end{pmatrix}$, off-diagonal entries of $K_{BB}$ nonpositive, $\Theta=(\Theta^B,0)$ and $K_{BB}\Theta^B$ componentwise positive. The families for different $m$ are distinct.

## Expansion

- Show admissibility forces the volatility factors to be a rank-$m$ affine image of the state, restricted to the positive orthant.
- Use invariant transformations (rotation, rescaling, translation) to normalize $\Sigma$, the variance loadings and the drift blocks.
- Check that the remaining restrictions are those for invariance of the domain of nonnegative variances, with the drift pointing inward where a variance factor is zero, giving maximal flexibility within the family. They do not keep a variance factor away from zero: for $N=m=1$, $\Sigma=K=1$ and $\Theta=\tfrac14$ they hold, but $2K\Theta<1$ and the factor reaches zero by the [Feller condition](feller-condition-cir-positivity.md).

## Depends on

- [Affine short-rate model](affine-short-rate-model.md)

## Proof depends on

- [Duffie-Kan characterization of exponential-affine bond prices](duffie-kan-affine-yield-riccati.md)

## Sources

- [Q. Dai and K. J. Singleton, Specification analysis of affine term structure models, Journal of Finance 55 (2000), 1943-1978](https://doi.org/10.1111/0022-1082.00278)
