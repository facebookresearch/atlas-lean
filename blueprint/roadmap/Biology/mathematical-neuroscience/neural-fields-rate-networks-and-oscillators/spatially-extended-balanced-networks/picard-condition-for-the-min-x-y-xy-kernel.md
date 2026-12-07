# Picard condition for the min(x,y)-xy kernel

This page concerns the example network on the unit interval. Its connectivity is proportional to min(x,y)−xy, and all its inputs share one spatial profile. The page asks which input profiles admit balanced firing rates in the limit of many neurons.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is $\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F]$ with $(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy$ and mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b$. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x$, $\boldsymbol F=(F_e,F_i)$, and $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$. The *first-kind equation* is $\mathcal W\boldsymbol r+\boldsymbol F=0$. Its solution gives the limiting balanced rates.

**Example.** Take $\Omega=[0,1]$ and $p_{ab}(x,y)=12\bar p_{ab}(\min(x,y)-xy)$, where $\bar p_{ab}$ is the network-averaged connection probability from $b$ to $a$. Then $w_{ab}=\overline w_{ab}\,k$ with $k(x,y)=\min(x,y)-xy$ and $\overline w_{ab}=12\bar p_{ab}j_{ab}q_b$. $\overline W$ is the $2\times2$ matrix with entries $\overline w_{ab}$ ($a,b\in\{e,i\}$). The kernel $k$ has eigenvalues $\mu_m=1/(m^2\pi^2)$ and orthonormal eigenfunctions $\phi_m(x)=\sqrt2\sin(m\pi x)$, $m=1,2,\dots$ ([Eigenvalues of the kernel min(x,y)-xy](eigenvalues-of-the-kernel-min-x-y-xy.md)). The inputs are separable, $F_a=\bar F_aF$ with constants $\bar F_e,\bar F_i$ and a profile $F\in L^2([0,1])$. Write $\overline{\boldsymbol F}=(\bar F_e,\bar F_i)$. The coefficient $\tilde F_m=\langle F,\phi_m\rangle$ is the $L^2$ inner product of $F$ with $\phi_m$.

**Theorem.** In this setting, suppose that the matrix $\overline W$ is invertible and that $\overline{\boldsymbol F}\neq0$. Then the first-kind equation has a solution in $L^2$ iff the Picard condition $\sum_m|\tilde F_m/\mu_m|^2<\infty$ holds.

## Expansion

Solvability of a first-kind equation with a compact operator is the Picard condition: in the shared-eigenbasis setting of the companion expansion, $\sum_m\|\widetilde W_m^{-1}\widetilde{\boldsymbol F}_m\|^2<\infty$, which in the separable case reads $\sum_m|\tilde F_m/\mu_m|^2<\infty$.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), Theorem 1, <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
