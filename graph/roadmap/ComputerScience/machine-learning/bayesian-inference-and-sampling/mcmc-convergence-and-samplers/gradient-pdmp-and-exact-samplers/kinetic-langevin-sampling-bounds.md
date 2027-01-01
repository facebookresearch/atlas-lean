# Dalalyan-Riou-Durand bounds for kinetic Langevin Monte Carlo

Kinetic Langevin dynamics contracts in a twisted Wasserstein distance at rate proportional to strong convexity over friction. For fixed curvature and friction parameters and an initial law at bounded Wasserstein distance from the target, its fixed-step discretization in dimension $p$ reaches Wasserstein error $\varepsilon$ after $O\bigl((\sqrt p/\varepsilon)\log(1/\varepsilon)\bigr)$ gradient evaluations as $\varepsilon\downarrow0$.

**Theorem (Dalalyan–Riou-Durand).** Let $\pi\propto e^{-f}$ on $\mathbb{R}^p$ with $f$ twice differentiable and $mI_p\preceq\nabla^2f\preceq MI_p$, $0<m\le M$. Consider the kinetic Langevin diffusion $dV_t=-(\gamma V_t+\nabla f(L_t))\,dt+\sqrt{2\gamma}\,dW_t$, $dL_t=V_t\,dt$ on phase space $\mathbb{R}^p\times\mathbb{R}^p$, and its KLMC discretization with step $h$, which integrates the linear part exactly and freezes $\nabla f$ over each step. Let the initial phase-space law be $N(0,I_p)\otimes\nu_0$ (velocity independent of position, position law $\nu_0$). If $\gamma\ge\sqrt{m+M}$ and $h\le m/(4\gamma M)$, the law $\nu_k$ of the position after $k$ steps satisfies

$$
W_2(\nu_k,\pi)\le\sqrt2\Bigl(1-\frac{0.75\,mh}{\gamma}\Bigr)^kW_2(\nu_0,\pi)+\frac{Mh\sqrt{2p}}{m} .
$$

The contraction behind the first term is in a twisted Euclidean metric on phase space (positions and velocities together); chains with equal positions and different velocities separate at first. Assume now that $W_2(\nu_0,\pi)<\infty$; otherwise the bound is empty. Choosing $h$ to make the second term at most $\varepsilon/2$ and $k$ of order $(\gamma/(mh))\log^+(2\sqrt2W_2(\nu_0,\pi)/\varepsilon)$, with $\log^+u=\max(\log u,0)$, gives accuracy $\varepsilon$; if $W_2(\nu_0,\pi)=0$ the first term vanishes for every $k$. So the iteration count depends logarithmically on the initial distance.

## Expansion

Show that the continuous dynamics contract in $W_2$ for product initial laws on phase space, using a linear change of coordinates mixing position and velocity in which the generator's drift is a contraction with rate of order $m/\gamma$ when $\gamma^2\ge m+M$. Bound the one-step discretization error of KLMC against the diffusion over a step of length $h$ in $L^2$, using smoothness and the stationary moments $E_\pi\|\nabla f\|^2\le Mp$. Combine the contraction and the local error by a standard telescoping argument to obtain the geometric term plus the bias $Mh\sqrt{2p}/m$, and project to positions.

## Depends on

- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../langevin-monte-carlo/wasserstein-lmc-le.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../langevin-monte-carlo/wasserstein-lmc-le.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- A. S. Dalalyan and L. Riou-Durand, *On sampling from a log-concave density using kinetic Langevin diffusions*, Bernoulli 26(3) (2020), 1956–1988, <https://doi.org/10.3150/19-BEJ1178>.
