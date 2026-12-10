# Separable balanced rates on the unit interval

This page concerns the example network on the unit interval. Its connectivity is proportional to min(x,y)−xy, and its excitatory and inhibitory inputs share one spatial profile. The page asks for the form of the limiting balanced firing rates when they exist.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is $\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F]$ with $(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy$ and mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b$. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x$, $\boldsymbol F=(F_e,F_i)$, and $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$. The *first-kind equation* is $\mathcal W\boldsymbol r+\boldsymbol F=0$. Its solution gives the limiting balanced rates.

**Example.** Take $\Omega=[0,1]$ and $p_{ab}(x,y)=12\bar p_{ab}(\min(x,y)-xy)$, where $\bar p_{ab}$ is the network-averaged connection probability from $b$ to $a$. Then $w_{ab}=\overline w_{ab}\,k$ with $k(x,y)=\min(x,y)-xy$ and $\overline w_{ab}=12\bar p_{ab}j_{ab}q_b$. $\overline W$ is the $2\times2$ matrix with entries $\overline w_{ab}$ ($a,b\in\{e,i\}$). The kernel $k$ has eigenvalues $\mu_m=1/(m^2\pi^2)$ and orthonormal eigenfunctions $\phi_m(x)=\sqrt2\sin(m\pi x)$, $m=1,2,\dots$ ([Eigenvalues of the kernel min(x,y)-xy](eigenvalues-of-the-kernel-min-x-y-xy.md)). For a profile $F\in L^2([0,1])$, the coefficient $\tilde F_m=\langle F,\phi_m\rangle$ is the $L^2$ inner product of $F$ with $\phi_m$. For constants $\bar F_e,\bar F_i$, $\overline{\boldsymbol F}=(\bar F_e,\bar F_i)$. The *Picard condition* is $\sum_m|\tilde F_m/\mu_m|^2<\infty$.

**Theorem.** Suppose that the matrix $\overline W$ is invertible and that the Picard condition $\sum_m|\tilde F_m/\mu_m|^2<\infty$ holds; for separable inputs $F_a=\bar F_aF$ the solution is then $-\overline W^{-1}\overline{\boldsymbol F}\sum_m(\tilde F_m/\mu_m)\phi_m$. That is, this series converges in $L^2$ and is the unique $L^2$ solution of the first-kind equation $\mathcal W\boldsymbol r+\boldsymbol F=0$.

Balance further needs this solution to be non-negative.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), Corollary 1, Eq. (12), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
