# Elliptic equilibrium of the 4-species LV chain

This page concerns the rescaled four-species Lotka–Volterra chain. It asks which of its equilibria can be elliptic, and when that equilibrium is an interior point at which all four species coexist and is elliptic.

**Model.** Four species with a strict trophic hierarchy ($x_1$ apex predator, $x_4$ prey of all, $x_2,x_3$ intermediate) evolve by $\dot{\mathbf x}=\mathbf x\odot(A\mathbf x+\mathbf r)$. Here $\mathbf x=(x_1,x_2,x_3,x_4)$ are the populations, $\mathbf r=(r_1,r_2,r_3,r_4)$ are real linear growth coefficients, $\odot$ is the entrywise product, and, after rescaling all interaction strengths to $1$,

$$
A=\begin{pmatrix}0&1&1&1\\-1&0&1&1\\-1&-1&0&1\\-1&-1&-1&0\end{pmatrix},
$$

so that

$$
\dot x_1=x_1(x_2+x_3+x_4+r_1),\ \ \dot x_2=x_2(-x_1+x_3+x_4+r_2),\ \ \dot x_3=x_3(-x_1-x_2+x_4+r_3),\ \ \dot x_4=x_4(-x_1-x_2-x_3+r_4).
$$

The constants $\mathbf k=(k_1,k_2,k_3,k_4)$ are

$$
k_1=-r_2+r_3-r_4,\ k_2=r_1-r_3+r_4,\ k_3=-r_1+r_2-r_4,\ k_4=r_1-r_2+r_3 .
$$

An equilibrium is elliptic when all four eigenvalues of the Jacobian of the system there are nonzero and purely imaginary. The open positive orthant is the set where all $x_i>0$.

**Proposition.** The only equilibrium that can be elliptic (all four Jacobian eigenvalues nonzero and purely imaginary) is

$$
\mathbf x_0=-\mathbf k=(r_2-r_3+r_4,\ -r_1+r_3-r_4,\ r_1-r_2+r_4,\ -r_1+r_2-r_3),
$$

and $\mathbf x_0$ lies in the open positive orthant iff all $k_i<0$, and it is then elliptic.

## Expansion

The equilibrium is $\mathbf x_0=-A^{-1}\mathbf r=-\mathbf k$, and it lies in the open positive orthant exactly when all $k_i<0$. The other seven equilibria (origin and six on coordinate planes) always have real eigenvalues. The Jacobian at $\mathbf x_0$ has rows $(0,-k_1,-k_1,-k_1)$, $(k_2,0,-k_2,-k_2)$, $(k_3,k_3,0,-k_3)$, $(k_4,k_4,k_4,0)$; its characteristic polynomial is even, $\lambda^4+\alpha\lambda^2+\beta$ with $\alpha=\sum_{i<j}k_ik_j$ and $\beta=\prod_ik_i$, so the eigenvalues are $\pm i\sqrt{(\alpha\pm\sqrt{\alpha^2-4\beta})/2}$. When all $k_i<0$, one has $\alpha>0$ and $\beta>0$, and the Jacobian $-\operatorname{diag}(\mathbf k)A$ is similar to the real skew-symmetric matrix $|\operatorname{diag}(\mathbf k)|^{1/2}A\,|\operatorname{diag}(\mathbf k)|^{1/2}$, so the discriminant $\alpha^2-4\beta$ is nonnegative and all four eigenvalues are nonzero and purely imaginary.

For general real $\mathbf k$ the eigenvalues are nonzero and purely imaginary exactly when both values $\lambda^2=(-\alpha\pm\sqrt{\alpha^2-4\beta})/2$ are real and negative, that is, when $\alpha>0$, $\beta>0$ and $\alpha^2\ge4\beta$. The source (Proposition 1) gives only the conditions $\alpha>0$, $\beta>0$ and asserts that $\alpha^2-4\beta\ge0$ always; that holds when all $k_i$ have the same sign but not in general: for $\mathbf k=(0.307,-2.575,-2.549,0.812)$ one has $\alpha\approx1.079>0$, $\beta\approx1.636>0$, $\alpha^2<4\beta$, and the Jacobian at $\mathbf x_0$ has eigenvalues $\pm0.608\pm0.954\,i$. The dichotomy that follows is biological: on integrable parameter sets the extra invariants confine trajectories so that populations grow without bound or collapse (no sustainable coexistence), whereas non-integrable parameter sets near an elliptic $\mathbf x_0$ show bounded chaotic motion (positive Lyapunov exponents, structured Poincaré sections) in which all four species persist.

## Sources

- H. Christodoulidi, T. E. Kouloukas, L. B. Drossos, T. Bountis, "Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability", arXiv:2609.13797 (2026), Section 3, Proposition 1 and the remark after it, <https://doi.org/10.48550/arXiv.2609.13797>.
