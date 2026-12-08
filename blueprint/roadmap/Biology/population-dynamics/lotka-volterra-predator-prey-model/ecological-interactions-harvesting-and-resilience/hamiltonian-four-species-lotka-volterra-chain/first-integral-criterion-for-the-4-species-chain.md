# First-integral criterion for the 4-species chain

This page concerns the rescaled four-species Lotka–Volterra chain. It asks when a function of the three first integrals of the growth-free case $\mathbf r=0$ is still a first integral for general growth coefficients $\mathbf r$.

**Model.** Four species with a strict trophic hierarchy ($x_1$ apex predator, $x_4$ prey of all, $x_2,x_3$ intermediate) have populations $\mathbf x=(x_1,x_2,x_3,x_4)$ and real linear growth coefficients $\mathbf r=(r_1,r_2,r_3,r_4)$. After rescaling all interaction strengths to $1$, they evolve by

$$
\dot x_1=x_1(x_2+x_3+x_4+r_1),\ \ \dot x_2=x_2(-x_1+x_3+x_4+r_2),\ \ \dot x_3=x_3(-x_1-x_2+x_4+r_3),\ \ \dot x_4=x_4(-x_1-x_2-x_3+r_4).
$$

The constants $k_i$ are

$$
k_1=-r_2+r_3-r_4,\ k_2=r_1-r_3+r_4,\ k_3=-r_1+r_2-r_4,\ k_4=r_1-r_2+r_3 .
$$

A first integral is a function of $\mathbf x$ that is constant along every solution of the system. Let

$$
I_1=\frac{x_2+x_3}{x_1x_4},\qquad I_2=\frac{(x_3+x_4)x_1}{x_2},\qquad I_3=\frac{(x_1+x_2)x_4}{x_3},
$$

the three independent first integrals of the case $\mathbf r=0$ (where $H_0=x_1+x_2+x_3+x_4=I_1I_2I_3-I_2-I_3$). The source (Sec. 4.1) prints $H_0=(I_1-1)I_2I_3$, which is false: at $\mathbf x=(2,1,1,1)$ one has $I_1=1$, so $(I_1-1)I_2I_3=0$ while $H_0=5$; the identity above follows by expanding $I_1I_2I_3=(x_2+x_3)(x_3+x_4)(x_1+x_2)/(x_2x_3)$ (for instance $\mathbf x=(1,2,3,4)$ gives $17.5-3.5-4=10$).

**Lemma.** If a differentiable $\Phi$ on a domain of $\mathbb R^3$ satisfies

$$
\frac{k_3x_2-k_2x_3}{x_2+x_3}\,I_1\partial_{I_1}\Phi+\frac{k_4x_3-k_3x_4}{x_3+x_4}\,I_2\partial_{I_2}\Phi+\frac{k_2x_1-k_1x_2}{x_1+x_2}\,I_3\partial_{I_3}\Phi=0,
$$

then $\Phi(I_1,I_2,I_3)$ is a first integral.

This recovers the two-parameter integrable families, e.g. $\mathbf k=(k_1,0,0,k_4)$ with integral $I_1$, $\mathbf k=(k_1,k_2,0,0)$ with $I_2$, $\mathbf k=(0,0,k_3,k_4)$ with $I_3$, and $\mathbf k=(k_1,-k_1,k_3,-k_3)$ with $I_2^{k_1}I_3^{-k_3}$.

## Sources

- H. Christodoulidi, T. E. Kouloukas, L. B. Drossos, T. Bountis, "Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability", arXiv:2609.13797 (2026), Section 4.1, Lemma 1, <https://doi.org/10.48550/arXiv.2609.13797>.
