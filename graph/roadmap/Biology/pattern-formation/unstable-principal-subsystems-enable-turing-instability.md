# Unstable principal subsystems enable diffusion-driven instability

Let $n \ge 1$ and let $A = (a_{ij}) \in \mathbb{R}^{n \times n}$ be the Jacobian of the kinetics $u_t = f(u)$ at a spatially uniform steady state $u_s$ of the reaction-diffusion system

$$\partial_t u_j = D_j \,\partial_x^2 u_j + f_j(u), \qquad j = 1, \dots, n,$$

with diffusion coefficients $D_1, \dots, D_n \ge 0$. A Fourier mode of wavenumber $k \in \mathbb{R}$ evolves under the matrix $C(k) = A - k^2 D$, $D = \operatorname{diag}(D_1, \dots, D_n)$. Assume $A$ is stable (every eigenvalue has negative real part). For a nonempty proper index set $J \subsetneq \{1, \dots, n\}$, write $A_J$ for the principal submatrix of $A$ on the rows and columns in $J$; the linear system $\dot v = A_J v$ is the **subsystem** on the species in $J$.

**Theorem (an unstable subsystem of order $n - 1$ with a wrong-sign determinant gives a steady Turing instability).** Suppose that for some index $j$ the principal submatrix on $J = \{1, \dots, n\} \setminus \{j\}$ has a determinant of the wrong sign, $\operatorname{sgn} \det A_J = (-1)^n$ (for $n = 1$, $A_J$ is the empty matrix, of determinant $1$, and this fails; for $n = 2$: $a_{ii} > 0$ for the index $i \ne j$, a self-activating species). Then $A_J$ has a positive real eigenvalue, and for every wavenumber $k \neq 0$ there is $\varepsilon_0 > 0$ such that for each $0 < \varepsilon < \varepsilon_0$, with $D_i = \varepsilon$ for all $i \ne j$, there is $\delta_c > 0$ for which $C(k)$ has the eigenvalue $0$ at $D_j = \delta_c$ and a positive real eigenvalue for every $D_j > \delta_c$. So the uniform state is stable for the kinetics but unstable for the reaction-diffusion system, through a steady (zero-eigenvalue) Turing bifurcation.

## Remarks

When $A$ is stable and every principal minor of order $1$ to $n - 1$ has the sign $(-1)^{|J|}$ or vanishes, $(-1)^n \det C(k) > 0$ for every $D \ge 0$ and every $k \ne 0$, so $0$ is never an eigenvalue of $C(k)$ and no steady Turing bifurcation occurs ([Principal-minor signs exclude Turing bifurcation](turing-and-wave-instabilities-in-n-component-systems/neg-one-pow-mul-det-sub-smul-diagonal-po.md)).

## Sources

- R. A. Satnoianu, M. Menzinger and P. K. Maini, "Turing instabilities in general systems", Journal of Mathematical Biology 41 (2000), 493–512, Section 2 (Theorems 1–3, Eqs. (2.23)–(2.25), Remark 5 and the definition of type-$p$ bifurcations), <https://doi.org/10.1007/s002850000056>.
- R. A. Satnoianu and P. van den Driessche, "Some remarks on matrix stability with application to Turing instability", Linear Algebra and its Applications (2004), Example 3.1 and the result following it, <https://doi.org/10.1016/j.laa.2004.04.003>.
- A. Anma, K. Sakamoto and T. Yoneda, "Unstable subsystems cause Turing instability", Kodai Mathematical Journal 35 (2012), 215–247, Section 1 (on Theorem 3 of Satnoianu, Menzinger and Maini), <https://doi.org/10.2996/kmj/1341401049>.
