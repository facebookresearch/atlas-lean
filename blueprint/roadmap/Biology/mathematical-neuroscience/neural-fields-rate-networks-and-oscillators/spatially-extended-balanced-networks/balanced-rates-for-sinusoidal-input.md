# Balanced rates for sinusoidal input

This page concerns the example network on the unit interval. Its connectivity is proportional to min(x,y)−xy, and its feedforward input has a half-sine spatial profile. The page asks what the firing rates are in the balanced limit of many neurons.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is $\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F]$ with $(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy$ and mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b$. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x$, $\boldsymbol F=(F_e,F_i)$, and $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$. The balanced rates are the solution of $\mathcal W\boldsymbol r+\boldsymbol F=0$, which gives the rates in the limit $N\to\infty$.

**Example.** Take $\Omega=[0,1]$ and $p_{ab}(x,y)=12\bar p_{ab}(\min(x,y)-xy)$, where $\bar p_{ab}$ is the network-averaged connection probability from $b$ to $a$. Then $w_{ab}=\overline w_{ab}\,k$ with $k(x,y)=\min(x,y)-xy$ and $\overline w_{ab}=12\bar p_{ab}j_{ab}q_b$. $\overline W$ is the $2\times2$ matrix with entries $\overline w_{ab}$. The inputs are separable, $F_a=\bar F_aF$ with $\overline{\boldsymbol F}=(\bar F_e,\bar F_i)$. The limiting rates are given by [Separable balanced rates on the unit interval](separable-balanced-rates-on-the-unit-interval.md).

**Theorem.** For $F(x)=\sin(\pi x)$ the balanced rates are $\boldsymbol r(x)=-\overline W^{-1}\overline{\boldsymbol F}\,\pi^2\sin(\pi x)$.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Comparison of mean-field theory to spiking network simulations", Eq. (14), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
