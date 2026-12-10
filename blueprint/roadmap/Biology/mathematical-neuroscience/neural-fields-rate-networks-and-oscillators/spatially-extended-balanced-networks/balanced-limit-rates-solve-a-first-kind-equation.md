# Balanced limit rates solve a first-kind equation

This page asks what equation the firing rates of a large, spatially extended balanced network of excitatory and inhibitory neurons must satisfy in the limit of many neurons. It asks this when the map from mean input to firing rate is not known.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is

$$\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F],\qquad(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy,$$

with mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b\in L^2(\Omega^2)$, so each $\mathcal W_{ab}$ is a compact Hilbert–Schmidt operator. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x\in\Omega$. The input vector is $\boldsymbol F=(F_e,F_i)$, and $\boldsymbol I=(I_e,I_i)$ is the mean total input. The vector $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$.

**Balance condition.** The network is balanced if $\|\boldsymbol r\|,\|\boldsymbol I\|$ stay $O(1)$ in $L^2(\Omega)$ as $N\to\infty$, where $\|\cdot\|$ is the $L^2(\Omega)$ norm. Then the $O(\sqrt N)$ excitation and inhibition cancel. Write $\boldsymbol r_\infty=\lim_{N\to\infty}\boldsymbol r$ when this limit exists.

**Theorem.** Let the network be balanced. Whatever the (nonlinear) input-to-rate map, any finite limit $\boldsymbol r_\infty$ must satisfy

$$\mathcal W\boldsymbol r_\infty+\boldsymbol F=0,$$

a linear Fredholm integral equation of the first kind.

## Expansion

Dividing the input equation by $\sqrt N$ shows $\mathcal W\boldsymbol r+\boldsymbol F=\boldsymbol I/\sqrt N\to0$ whenever $\boldsymbol I$ stays bounded. For a rate model $\tau\dot{\boldsymbol r}=-\boldsymbol r+g(\boldsymbol I)$ any fixed point satisfies $\mathcal W\boldsymbol r+\boldsymbol F=g^{-1}(\boldsymbol r)/\sqrt N$, which tends to the first-kind equation.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Mean field theory of balance in spatially extended networks without translational invariance", Eq. (9), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
