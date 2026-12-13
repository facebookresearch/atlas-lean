# Linear instability of the homogeneous state of nonlocal multi-species advection–diffusion

On the flat torus $\mathbb T = \prod_{h=1}^n [0, L_h]$ ($n \ge 1$, all $L_h > 0$, periodic boundary conditions) consider $N \ge 1$ species with densities $u_i(x,t)$ moving by diffusion and nonlocal advection:

$$\frac{\partial u_i}{\partial t} = D_i \Delta u_i + \nabla \cdot \Bigl( u_i \sum_{j=1}^N \gamma_{ij} \nabla (K * u_j) \Bigr), \qquad i = 1, \dots, N,$$

where $D_i > 0$, $\gamma_{ij} \in \mathbb{R}$, and the kernel $K$ is a function on $\mathbb T$ (an $L$-periodic function on $\mathbb R^n$) that is even ($K(x) = K(-x)$), non-negative and integrable with $\int_{\mathbb T} K\,dx = 1$. For masses $p_i > 0$ put $\bar u_i = p_i/|\mathbb T|$; then $\bar u_i > 0$, $\int_{\mathbb T} \bar u_i\,dx = p_i$, and $\bar u = (\bar u_1, \dots, \bar u_N)$ is a homogeneous steady state.

**Proposition (dispersion relation).** For $C^2$ periodic $v = (v_1, \dots, v_N)$, the right-hand side linearizes at $\bar u$ to $D_i \Delta v_i + \bar u_i \sum_j \gamma_{ij} \Delta (K * v_j)$. The plane waves $e^{i\kappa\cdot x}$ that are periodic on $\mathbb T$ are exactly those with $\kappa = \kappa(q) = (2\pi q_1/L_1, \dots, 2\pi q_n/L_n)$, $q \in \mathbb Z^n$ (the $q_h$ may have mixed signs). For $q \ne 0$, $|\kappa(q)|^2 > 0$ and every mode $w\, e^{\lambda t + i\kappa(q)\cdot x}$ has spatial mean zero; $\kappa$ and $-\kappa$ give the same real modes. A mode $w\, e^{\lambda t + i\kappa\cdot x}$ with $\lambda \in \mathbb C$, $w \in \mathbb C^N$, taken for all real $t$, solves the linearized equation iff $\lambda w = |\kappa|^2 \mathcal L(\kappa)\, w$, where

$$\mathcal L(\kappa)_{ii} = -D_i - \gamma_{ii}\bar u_i \hat K(\kappa), \qquad \mathcal L(\kappa)_{ij} = -\gamma_{ij}\bar u_i \hat K(\kappa) \quad (i \ne j),$$

and $\hat K(\kappa) = \int_{\mathbb T} K(x) e^{-i\kappa\cdot x}\,dx$ is real and even in $\kappa$. Call $\bar u$ linearly unstable when some such mode with $q \ne 0$ and $w \ne 0$ solves the linearized equation and $|w\, e^{\lambda t}|$ tends to infinity as $t \to \infty$. Then $\bar u$ is linearly unstable iff some $q \ne 0$ gives $\mathcal L(\kappa(q))$ an eigenvalue with positive real part, and it suffices to let $q$ run over one representative of each pair $\{q, -q\}$. If $\gamma_{ij} = \gamma_{ji}$ and all $\bar u_i$ are equal, $\mathcal L(\kappa)$ is symmetric and its eigenvalues are real.

**Two species.** For $N = 2$ the eigenvalues of $\mathcal L(\kappa)$ are

$$\lambda^\pm = \tfrac12\Bigl[ -(\gamma_{11}\bar u_1 + \gamma_{22}\bar u_2)\hat K - (D_1 + D_2) \pm \sqrt{\Delta} \Bigr],$$

$$\Delta = \bigl((\gamma_{11}\bar u_1 - \gamma_{22}\bar u_2)^2 + 4\gamma_{12}\gamma_{21}\bar u_1\bar u_2\bigr)\hat K^2 + 2(D_1 - D_2)(\gamma_{11}\bar u_1 - \gamma_{22}\bar u_2)\hat K + (D_1 - D_2)^2,$$

which are real when $\gamma_{12} = \gamma_{21}$. In the symmetric case $p_1 = p_2 = 1$, $L_h = 1$, $D_1 = D_2$, $\gamma_{11} = \gamma_{22}$,
$\gamma_{12} = \gamma_{21}$, the homogeneous state is linearly unstable iff for some admissible $\kappa \ne 0$

$$-\gamma_{11}\hat K(\kappa) + |\gamma_{12}\hat K(\kappa)| > D_1 .$$

## Remarks

The source's claims beyond the statement above. Giunta et al. (2022), Sect. 2: "the total mass of each species $i$ is conserved in time" (Eq. (4)); the wave vector's components "must satisfy the boundary conditions (3). We thus have $\kappa_i=\frac{2 \pi q_{i}}{L_i}$, with $q_i \in \mathbb{N}$" (Eq. (8); display set inline), which for $n \ge 2$ leaves out the mixed-sign modes stated above; and, when $p_1 = p_2 = 1$, $L_1 = \cdots = L_N = 1$, $D_1 = D_2$, $\gamma_{12} = \gamma_{21}$ and $\gamma_{11} = \gamma_{22}$, "the system admits a linear instability if there exists at least one $\boldsymbol{\kappa} >0$ such that" $-\gamma_{11}\hat K(\kappa) + |\gamma_{12}\hat K(\kappa)| > D_1$ (Eq. (14)).

## Sources

- V. Giunta, T. Hillen, M. A. Lewis, and J. R. Potts, "Detecting minimum energy states and multi-stability in nonlocal advection–diffusion models for interacting species", Journal of Mathematical Biology (2022), <https://doi.org/10.1007/s00285-022-01824-1> (PMC9585017).
