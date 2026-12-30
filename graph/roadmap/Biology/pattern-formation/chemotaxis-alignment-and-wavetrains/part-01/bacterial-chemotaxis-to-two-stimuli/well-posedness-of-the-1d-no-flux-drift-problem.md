# Well-posedness of the 1D no-flux drift problem

This page concerns the one-dimensional advection–diffusion equation that approximates *E. coli* chemotaxis to MeAsp and serine on an interval, closed by no-flux boundary conditions. It asks whether this problem has a solution for every admissible initial density, and how that solution behaves in time.

**Setting.** Cells swim in $[0,L]$, which contains MeAsp at concentration $S_1(x)$ and serine at concentration $S_2(x)$. The cells sense these through the receptors Tar and Tsr, present in their clusters in ratio $\gamma=\text{Tar}/\text{Tsr}$. In the shallow-gradient regime the cell density $n(x,t)$ is approximated by the problem

$$
\partial_tn=\partial_x\big(D\,\partial_xn-\chi\,V(x)\,n\big)\quad\text{on }[0,L]\times[0,\infty),\qquad D=\frac{\nu^2}{\lambda_0+rq^H},\quad \chi=\frac{rNHq^H(q-1)\nu^2}{(\lambda_0+rq^H)\big(Npq(q-1)-\lambda_0-rq^H\big)},
$$

where $S_i'=dS_i/dx$, $\nu$ is the run speed, and $\lambda_0+ra^H$ is the tumbling rate at kinase activity $a$. In that rate, $\lambda_0$ is the rotational diffusion, $H$ is the Hill coefficient of the motor's response curve, and $r=1/(\tau q^H)$ with $\tau$ the average run time. Further, $N$ is the number of receptors in a cluster, $q$ is the adapted activity level, and $p$ is the speed of methylation adaptation.

**Lemma.** Let $V(x)=\frac{\gamma}{1+\gamma}\frac{S_1'(x)}{S_1(x)}+\frac{1}{1+\gamma}\frac{S_2'(x)}{S_2(x)}$ be continuous on $[0,L]$. Then for every smooth nonnegative initial datum $n(\cdot,0)=n_0$, the problem with the Robin (no-flux) boundary conditions $\partial_xn=\frac{\chi}{D}V\,n$ at $x=0$ and $x=L$ has a unique solution, uniformly bounded in $x$ and $t$.

## Sources

- Jeungeun Park, Zahra Aminzare, "A Mathematical Description of Bacterial Chemotaxis in Response to Two Stimuli", arXiv:2006.00688 (2020), Section 2 (microscopic model), Section 3, Proposition 1 and Lemma 1, <https://doi.org/10.48550/arXiv.2006.00688>.
