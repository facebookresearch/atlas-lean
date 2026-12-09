# Tar/Tsr threshold for chemotactic preference

This page asks which of two opposing attractant gradients, MeAsp and serine, a population of *E. coli* follows in a one-dimensional channel. It also asks how the answer depends on the ratio of the Tar and Tsr receptors in the cells' receptor clusters.

**Setting.** Cells swim in $[0,L]$, which contains MeAsp at concentration $S_1(x)$ and serine at concentration $S_2(x)$, with $S_i'=dS_i/dx$. The cells sense these through the receptors Tar and Tsr, present in their clusters in ratio $\gamma=\text{Tar}/\text{Tsr}$. The drift is
$$
V(x,\gamma)=\frac{\gamma}{1+\gamma}\frac{S_1'(x)}{S_1(x)}+\frac{1}{1+\gamma}\frac{S_2'(x)}{S_2(x)},
$$
and the cell density $n(x,t)$ evolves by $\partial_tn=\partial_x\big(D\,\partial_xn-\chi\,V\,n\big)$ with the no-flux boundary conditions $\partial_xn=\frac{\chi}{D}V\,n$ at $x=0$ and $x=L$. The coefficients are $D=\frac{\nu^2}{\lambda_0+rq^H}$ and $\chi=\frac{rNHq^H(q-1)\nu^2}{(\lambda_0+rq^H)(Npq(q-1)-\lambda_0-rq^H)}$. In these, $\nu$ is the run speed and $\lambda_0+ra^H$ is the tumbling rate at kinase activity $a$, where $\lambda_0$ is the rotational diffusion, $H$ is the Hill coefficient of the motor's response curve, and $r=1/(\tau q^H)$ with $\tau$ the average run time. Further, $N$ is the number of receptors in a cluster, $q$ is the adapted activity level, and $p$ is the speed of methylation adaptation.

The steady state of this problem is $\Phi(x)=\Phi(c_0)\exp\{\frac{\chi}{D}\int_{c_0}^xV(y,\gamma)\,dy\}$ for a point $c_0$ with $\Phi(c_0)>0$. Cells start at an interior point $x_0\in(0,L)$ of the channel. They accumulate to the right of $x_0$ when $\Phi$ attains its maximum on $(x_0,L]$, and they accumulate to the left of $x_0$ when $\Phi$ attains its maximum on $[0,x_0)$.

**Lemma (receptor-ratio threshold).** Let $S_1$ be increasing and $S_2$ decreasing on $[0,L]$, write the drift as $V(x,\gamma)$, assume $\partial V/\partial x\le0$ for every $\gamma>0$, and let cells start at $x_0\in(0,L)$. Then there is $\gamma^*>0$ with $V(x_0,\gamma^*)=0$ such that cells accumulate to the right of $x_0$ (towards MeAsp) if $\gamma>\gamma^*$ and to the left (towards serine) if $\gamma<\gamma^*$. Explicitly $\gamma^*(x_0)=-\frac{S_2'/S_2}{S_1'/S_1}(x_0)$, the ratio of the two relative gradients, which is positive because $S_1'>0>S_2'$.

The value of $\gamma^*$ follows from setting $V(x_0,\gamma^*)=0$ in the formula for $V$ above: this gives $\gamma^*\,\frac{S_1'}{S_1}(x_0)+\frac{S_2'}{S_2}(x_0)=0$, and solving for $\gamma^*$ gives the explicit formula.

## Expansion

Because Tar and Tsr signals are integrated by the same cluster before driving the motor, the population responds to a single effective gradient, the drift $V$, a $\gamma$-weighted average of the two log-gradients. Its sign decides the direction of drift, so even when one attractant has the larger concentration and the steeper (relative) gradient, cells with a small Tar/Tsr ratio go up the other gradient. The threshold is a bifurcation in the receptor ratio, consistent with experiments in which cells switch preference between serine and MeAsp as their Tar/Tsr ratio changes during growth. Agent-based simulations confirm the predicted switch.

## Sources

- Jeungeun Park, Zahra Aminzare, "A Mathematical Description of Bacterial Chemotaxis in Response to Two Stimuli", arXiv:2006.00688 (2020), Section 3, Lemma 2, <https://doi.org/10.48550/arXiv.2006.00688>.
