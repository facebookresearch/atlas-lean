# Finite-N rates diverge if no balanced solution

This page asks how the solution of the finite-size rate equation of a spatially extended network behaves as the number of neurons grows. It looks at the case where the limiting balanced rate equation has no solution.

**Model.** A network of $N$ neurons ($N_e=q_eN$ excitatory, $N_i=q_iN$ inhibitory) sits on a compact domain $\Omega$. A neuron at $x$ in population $a$ receives a synapse of strength $j_{ab}/\sqrt N$ from a neuron at $y$ in population $b$ with probability $p_{ab}(x,y)$ ($j_{ae}>0$, $j_{ai}<0$), plus feedforward input $\sqrt N\,F_a(x)$ with $F_a\in L^2(\Omega)$. With rates $\boldsymbol r=(r_e,r_i)$, the mean input is

$$\boldsymbol I=\sqrt N\,[\mathcal W\boldsymbol r+\boldsymbol F],\qquad(\mathcal W_{ab}r_b)(x)=\int_\Omega w_{ab}(x,y)\,r_b(y)\,dy,$$

with mean-field kernels $w_{ab}=p_{ab}j_{ab}q_b\in L^2(\Omega^2)$, so each $\mathcal W_{ab}$ is a compact Hilbert–Schmidt operator. Here $r_a(x)$ is the expected firing rate of a neuron in population $a\in\{e,i\}$ at $x\in\Omega$. The input vector is $\boldsymbol F=(F_e,F_i)$, and $\boldsymbol I=(I_e,I_i)$ is the mean total input. The vector $\mathcal W\boldsymbol r$ has components $\mathcal W_{ae}r_e+\mathcal W_{ai}r_i$. The *first-kind equation* is $\mathcal W\boldsymbol r+\boldsymbol F=0$.

**Finite-$N$ correction.** Take a rectified-linear rate approximation $r_a=g_a[I_a]_+$, where $g_a>0$ is the neurons' gain and $[\cdot]_+$ is the positive part. With positive rates, this approximation gives

$$\mathcal W\boldsymbol r+\boldsymbol F=\epsilon D\boldsymbol r,\qquad\epsilon=1/\sqrt N,\quad D=\operatorname{diag}(1/g_e,1/g_i),$$

which is generically solvable ([Finite-N rate equation is generically solvable](finite-n-rate-equation-is-generically-solvable.md)). Its solution is written $\boldsymbol r_\epsilon$.

**Theorem.** Consider the finite-$N$ equation $\mathcal W\boldsymbol r+\boldsymbol F=\epsilon D\boldsymbol r$; its solution $\boldsymbol r_\epsilon$ is unbounded in $L^2$ as $\epsilon\to0$ whenever the first-kind equation has no solution in $L^2$.

## Expansion

If $\boldsymbol r_\epsilon$ stayed bounded along a sequence $\epsilon\to0$, a weakly convergent subsequence would have a limit $\boldsymbol r$ with $\mathcal W\boldsymbol r_\epsilon\to\mathcal W\boldsymbol r$ in norm ($\mathcal W$ is compact) and $\epsilon D\boldsymbol r_\epsilon\to0$, so $\mathcal W\boldsymbol r+\boldsymbol F=0$; this gives the divergence statement. The converse can fail: in the separable case, if $D^{-1}\overline W$ has a positive eigenvalue $\theta$, the mode-$m$ matrix $\epsilon D-\mu_m\overline W$ is singular at $\epsilon=\theta\mu_m\to0$, so $\boldsymbol r_\epsilon$ is unbounded as $\epsilon\to0$ even when a balanced solution exists.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Mean field theory of balance in spatially extended networks without translational invariance", paragraph after Eq. (10), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
