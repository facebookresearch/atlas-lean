# Finite-N rate equation is generically solvable

This page concerns the finite-size correction to the balanced rate equation of a spatially extended network. This correction comes from a rectified-linear approximation of the map from input to rate. The page asks for which feedforward inputs the correction has a solution.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is

$$\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F],\qquad(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy,$$

with mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b\in L^2(\Omega^2)$, so each $\mathcal W_{ab}$ is a compact Hilbert–Schmidt operator. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x\in\Omega$. The input vector is $\boldsymbol F=(F_e,F_i)$, and $\boldsymbol I=(I_e,I_i)$ is the mean total input. The vector $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$. The limiting balanced rates solve the first-kind equation $\mathcal W\boldsymbol r+\boldsymbol F=0$.

**Finite-$N$ correction.** Take a rectified-linear rate approximation $r_a=g_a[I_a]_+$, where $g_a>0$ is the neurons' gain and $[\cdot]_+$ is the positive part. With positive rates, this approximation gives

$$\mathcal W\boldsymbol r+\boldsymbol F=\epsilon D\boldsymbol r,\qquad\epsilon=1/\sqrt N,\quad D=\operatorname{diag}(1/g_e,1/g_i).$$

**Theorem.** The finite-$N$ equation $\mathcal W\boldsymbol r+\boldsymbol F=\epsilon D\boldsymbol r$ is an equation of the second kind that is generically solvable for every $\boldsymbol F$.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Mean field theory of balance in spatially extended networks without translational invariance", Eq. (10) and the paragraph after it, <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
