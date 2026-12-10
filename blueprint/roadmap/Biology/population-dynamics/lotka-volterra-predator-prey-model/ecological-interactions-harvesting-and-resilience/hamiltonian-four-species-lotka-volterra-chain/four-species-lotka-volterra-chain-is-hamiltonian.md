# Four-species Lotka–Volterra chain is Hamiltonian

This page concerns the four-species Lotka–Volterra chain with a strict trophic hierarchy. It asks which Poisson bracket and which function make the rescaled equations of motion Hamiltonian on the positive orthant.

**Model.** Four species with a strict trophic hierarchy ($x_1$ apex predator, $x_4$ prey of all, $x_2,x_3$ intermediate) evolve by

$$
\dot{\mathbf x}=\mathbf x\odot(A\mathbf x+\mathbf r),\qquad
A=\begin{pmatrix}0&a_2&a_3&a_4\\-a_1&0&a_3&a_4\\-a_1&-a_2&0&a_4\\-a_1&-a_2&-a_3&0\end{pmatrix},\quad a_i>0,
$$

where $\mathbf x=(x_1,x_2,x_3,x_4)$ are the populations, $\mathbf r=(r_1,r_2,r_3,r_4)$ are real linear growth coefficients, and $\odot$ is the entrywise product, so each extinction hyperplane $x_i=0$ is invariant. After rescaling, $a_i=1$ without loss of generality:

$$
\dot x_1=x_1(x_2+x_3+x_4+r_1),\ \ \dot x_2=x_2(-x_1+x_3+x_4+r_2),\ \ \dot x_3=x_3(-x_1-x_2+x_4+r_3),\ \ \dot x_4=x_4(-x_1-x_2-x_3+r_4).
$$

**Proposition.** On the positive orthant the system is Hamiltonian for the log-canonical Poisson bracket $\{x_i,x_j\}=x_ix_j$ ($i<j$) with

$$
H(\mathbf x)=\sum_{i=1}^4\big(x_i+k_i\log x_i\big),\qquad
k_1=-r_2+r_3-r_4,\ k_2=r_1-r_3+r_4,\ k_3=-r_1+r_2-r_4,\ k_4=r_1-r_2+r_3 .
$$

## Sources

- H. Christodoulidi, T. E. Kouloukas, L. B. Drossos, T. Bountis, "Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability", arXiv:2609.13797 (2026), Section 2, <https://doi.org/10.48550/arXiv.2609.13797>.
