# 1D advection-diffusion limit for two stimuli

This page concerns the macroscopic description of a population of *E. coli* swimming in an interval $[0,L]$ that contains two attractants, MeAsp and serine. It asks under which conditions the cell density obeys an advection–diffusion equation, and with which diffusion and drift coefficients.

**Model.** *E. coli* cells run at constant speed $\nu>0$ to the right or to the left and tumble at rate $\lambda(a)=\lambda_0+ra^H$, which depends on the kinase activity $a$ of their mixed receptor clusters. Here $\lambda_0$ is the rotational diffusion, $H$ is the Hill coefficient of the flagellar motor's response curve, and $r=1/(\tau q^H)$ with $\tau$ the average run time. Clusters of $N$ receptors contain Tar (sensing MeAsp, concentration $S_1(x)$) and Tsr (sensing serine, concentration $S_2(x)$) in ratio $\gamma=\text{Tar}/\text{Tsr}$. A heterogeneous MWC model gives activity relaxing (through methylation adaptation with speed $p$) towards an adapted level $q$, driven by the weighted log-sensing signal

$$
\frac{\gamma}{1+\gamma}\,\frac{S_1'(x)}{S_1(x)}+\frac{1}{1+\gamma}\,\frac{S_2'(x)}{S_2(x)},
$$

where $S_i'=dS_i/dx$. Explicitly, a cell moving to the right ($+$) or to the left ($-$) has $\frac{da}{dt}=f_0(a)\pm\nu f_1(a,x)$, with $f_0(a)=pN\,a(a-q)(a-1)$ and $f_1(a,x)$ equal to $N\,a(a-1)$ times the signal above.

The population density of run-and-tumble cells with internal state is described by a velocity-jump transport equation. The densities $p^\pm(x,a,t)$ of cells at $x$ with activity $a$ moving to the right and to the left satisfy

$$
\partial_tp^\pm\pm\nu\,\partial_xp^\pm+\partial_a\big[(f_0\pm\nu f_1)\,p^\pm\big]=\tfrac12\,\lambda(a)\,(p^\mp-p^\pm),
$$

and the cell density is $n(x,t)=\int\big(p^+(x,a,t)+p^-(x,a,t)\big)\,da$.

**Proposition (advection–diffusion limit, 1D).** If the densities decay exponentially in the internal variable, $p^\pm(x,a,t)\le C(x,t)\,e^{-c(x,t)\,a}$ for some positive functions $C$ and $c$, and the gradients are shallow,

$$
\Big|\frac{\gamma}{1+\gamma}\frac{S_1'(x)}{S_1(x)}+\frac{1}{1+\gamma}\frac{S_2'(x)}{S_2(x)}\Big|\le\min\{q,1-q\}\,\frac{p}{\nu}\qquad(x\in[0,L]),
$$

then the cell density $n(x,t)$ is approximated by

$$
\partial_tn=\partial_x\Big(D\,\partial_xn-\chi\Big(\frac{\gamma}{1+\gamma}\frac{S_1'}{S_1}+\frac1{1+\gamma}\frac{S_2'}{S_2}\Big)n\Big),\qquad
D=\frac{\nu^2}{\lambda_0+rq^H},\quad \chi=\frac{rNHq^H(q-1)\nu^2}{(\lambda_0+rq^H)\big(Npq(q-1)-\lambda_0-rq^H\big)} .
$$

## Remarks

The source's claims beyond the statement above. In two dimensions, under its Assumptions 1–3 and the shallow condition (44) on the weighted log-gradients (Lemma 3), the source derives an advection–diffusion equation for the cell density $n(x,y,t)$, Eq. (45), with drift along the corresponding weighted gradient (Section 5, §5.1).

## Sources

- Jeungeun Park, Zahra Aminzare, "A Mathematical Description of Bacterial Chemotaxis in Response to Two Stimuli", arXiv:2006.00688 (2020), Section 2 (microscopic model), Section 3, Proposition 1; Section 5 (Assumptions 1–3), §5.1, Lemma 3 and Eq. (45), <https://doi.org/10.48550/arXiv.2006.00688>.
