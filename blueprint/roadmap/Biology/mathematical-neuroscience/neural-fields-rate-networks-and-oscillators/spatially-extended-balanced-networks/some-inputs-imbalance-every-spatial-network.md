# Some inputs imbalance every spatial network

This page asks whether a spatially extended network of excitatory and inhibitory neurons can stay balanced for every feedforward input profile. In the limit of many neurons, its firing rates must solve a linear integral equation of the first kind.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is

$$\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F],\qquad(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy,$$

with mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b\in L^2(\Omega^2)$, so each $\mathcal W_{ab}$ is a compact Hilbert–Schmidt operator. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x\in\Omega$. The input vector is $\boldsymbol F=(F_e,F_i)$, and $\boldsymbol I=(I_e,I_i)$ is the mean total input. The vector $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$, so $\mathcal W$ is compact too.

**Balance condition.** The network is balanced if $\|\boldsymbol r\|,\|\boldsymbol I\|$ stay $O(1)$ in $L^2(\Omega)$ as $N\to\infty$, where $\|\cdot\|$ is the $L^2(\Omega)$ norm. Then the $O(\sqrt N)$ excitation and inhibition cancel. Any finite limit of the rates of a balanced network must satisfy the first-kind equation $\mathcal W\boldsymbol r+\boldsymbol F=0$, which is a linear Fredholm integral equation of the first kind ([Balanced limit rates solve a first-kind equation](balanced-limit-rates-solve-a-first-kind-equation.md)). Balance further requires the solution to be non-negative and stable.

**Theorem.** Consider the first-kind equation $\mathcal W\boldsymbol r+\boldsymbol F=0$. Because $\mathcal W$ is compact, there always exist input profiles $\boldsymbol F$ for which it has no solution: every spatially extended network is imbalanced by some inputs.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Mean field theory of balance in spatially extended networks without translational invariance", paragraph after Eq. (9), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
