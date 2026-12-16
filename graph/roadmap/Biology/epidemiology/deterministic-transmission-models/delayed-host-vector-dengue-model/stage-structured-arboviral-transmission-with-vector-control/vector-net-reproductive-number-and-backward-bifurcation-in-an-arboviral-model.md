# Vector net reproductive number and backward bifurcation in a stage-structured arboviral model

**Model.** A host-vector model for arboviral diseases (dengue, chikungunya, yellow fever) couples humans, split into susceptible, vaccinated (with waning vaccine immunity), exposed, infectious and immune classes, with constant recruitment of susceptible humans (which the source also calls immigration) and disease-induced death rate $\delta\ge0$, to a vector population with aquatic stages egg $E$, larva $L$, pupa $P$ and adult females that are susceptible, exposed or infectious. The aquatic dynamics are

$$\dot E=\mu_b\Bigl(1-\frac{E}{\alpha_2\Gamma_E}\Bigr)N_v-(s+\mu_E+\eta_1)E,\qquad \dot L=sE\Bigl(1-\frac{L}{\alpha_2\Gamma_L}\Bigr)-(l+\mu_L+\eta_2)L,\qquad \dot P=lL-(\theta+\mu_P)P,$$

where $N_v$ is the adult female population, $\mu_b$ the egg-laying rate, $s,l,\theta$ the stage transition rates, $\Gamma_E,\Gamma_L$ the breeding-site capacities, and the controls are mechanical removal of breeding sites ($\alpha_2\le1$), egg and larva chemical mortality $\eta_1,\eta_2$, adulticide mortality $c_m$ (adults die at rate $\mu_v+c_m$) and individual protection $\alpha_1$, which multiplies both forces of infection by $1-\alpha_1$. Transmission uses standard incidence: with total human population $N_h=S_h+V_h+E_h+I_h+R_h$, biting rate $a$, transmission probabilities $\beta_{hv}$ (vector to human) and $\beta_{vh}$ (human to vector), and factors $\eta_v,\eta_h$ for the infectiousness of exposed vectors and exposed humans, the forces of infection are

$$
\lambda_h^c=(1-\alpha_1)\frac{a\beta_{hv}(\eta_vE_v+I_v)}{N_h},\qquad \lambda_v^c=(1-\alpha_1)\frac{a\beta_{vh}(\eta_hE_h+I_h)}{N_h},
$$

and the human and adult-vector equations of the source's system (3) are

$$
\begin{aligned}
\dot S_h&=\Lambda_h+\omega V_h-(\lambda_h^c+\xi+\mu_h)S_h, & \dot V_h&=\xi S_h-\big((1-\epsilon)\lambda_h^c+\omega+\mu_h\big)V_h,\\
\dot E_h&=\lambda_h^c\big(S_h+(1-\epsilon)V_h\big)-(\mu_h+\gamma_h)E_h, & \dot I_h&=\gamma_hE_h-(\mu_h+\delta+\sigma)I_h,\\
\dot R_h&=\sigma I_h-\mu_hR_h, & \dot S_v&=\theta P-\lambda_v^cS_v-(\mu_v+c_m)S_v,\\
\dot E_v&=\lambda_v^cS_v-(\mu_v+\gamma_v+c_m)E_v, & \dot I_v&=\gamma_vE_v-(\mu_v+c_m)I_v,
\end{aligned}
$$

with $N_v=S_v+E_v+I_v$, recruitment rate $\Lambda_h$, vaccination rate $\xi$, waning rate $\omega$, vaccine efficacy $\epsilon$, natural death rates $\mu_h,\mu_v$, incubation rates $\gamma_h,\gamma_v$ and recovery rate $\sigma$.

**Thresholds.** With $k_5=s+\mu_E+\eta_1$, $k_6=l+\mu_L+\eta_2$, $k_7=\theta+\mu_P$, $k_8=\mu_v+c_m$, the *net reproductive number* of the vector population is

$$\mathcal N=\frac{\mu_b\,\theta\, l\, s}{k_5k_6k_7k_8},$$

the expected number of adult females produced by one adult female through the egg, larva and pupa stages when breeding sites are unsaturated. With $k_2=\omega+\mu_h$, $k_3=\mu_h+\gamma_h$, $k_4=\mu_h+\delta+\sigma$, $k_9=\mu_v+\gamma_v+c_m$, $\pi=1-\epsilon$, $K_E=\alpha_2\Gamma_E$ and $K_L=\alpha_2\Gamma_L$, the basic reproduction number at the disease-free equilibrium $\mathcal E_1$ with a positive vector population is given by (the source's (8))

$$
R_0^2=\frac{a^2(1-\alpha_1)^2\beta_{hv}\beta_{vh}\,\mu_hk_5k_6(\gamma_h+k_4\eta_h)(\gamma_v+k_8\eta_v)(k_2+\pi\xi)K_EK_L(\mathcal N-1)}{k_3k_4k_8k_9\,\mu_b\Lambda_h(k_2+\xi)(k_6K_L+sK_E)},
$$

and $R_1:=R_0^2\big|_{\delta=0}$; the disease-induced death rate $\delta$ enters $R_0$ through $k_4$, so at $\delta=0$ one has $R_1=R_0^2$.

**Theorem.**

1. Let $D$ be the positively invariant region of non-negative states with $N_h\le\Lambda_h/\mu_h$, $E\le K_E$, $L\le K_L$, $P\le lK_L/k_7$ and $N_v\le\theta lK_L/(k_7k_8)$. For any non-negative initial data, solutions approach $D$ asymptotically (for instance $\limsup_{t\to\infty} N_h(t)\le\Lambda_h/\mu_h$, and similarly for the vector compartments, though trajectories starting outside $D$ need not enter $D$ in finite time). For solutions starting in $D$, if $\mathcal N\le1$, the trivial (vector-free and disease-free) equilibrium is globally asymptotically stable on $D$ (Theorem 3.2).
2. If $\mathcal N>1$, the trivial equilibrium is unstable, and the disease-free equilibrium with a positive vector population is locally asymptotically stable whenever the basic reproduction number $R_0<1$.
3. If $\mathcal N>1$ and $\delta=0$, there is a unique endemic equilibrium when $R_1>1$ and none otherwise; if $\delta>0$, there is at least one endemic equilibrium when $R_0>1$ and there may be zero, one or several when $R_0<1$.
4. Take $\beta_{hv}$ as bifurcation parameter, with critical value $\beta_{hv}^*$ solving $R_0=1$, and suppose that $0$ is a simple eigenvalue of the Jacobian $J$ of the full system at $\mathcal E_1$ with $\beta_{hv}=\beta_{hv}^*$ and that all other eigenvalues of $J$ have negative real parts; $\mathcal E_1$ is an equilibrium for every value of $\beta_{hv}$. Let $\mathbf v$ and $\mathbf w$ be left and right eigenvectors of $J$ for the eigenvalue $0$, oriented so that $w_8>0$ and normalized by $\mathbf v\cdot\mathbf w=1$, and suppose that $w_j>0$ at every coordinate $j$ at which $\mathcal E_1$ vanishes. With $f_k$ the right-hand side of the $k$-th equation in the state order $(S_h,V_h,E_h,I_h,R_h,S_v,E_v,I_v,E,L,P)$, put $\mathcal A_1=\sum_{k,i,j}v_kw_iw_j\,\partial^2f_k/\partial x_i\partial x_j$ and $\mathcal A_2=\sum_{k,i}v_kw_i\,\partial^2f_k/\partial x_i\partial\beta_{hv}$, evaluated at $(\mathcal E_1,\beta_{hv}^*)$. The right-hand side is twice continuously differentiable near $\mathcal E_1$, since $N_h>0$ there. Then $\mathcal A_2>0$, and the local bifurcation at $R_0=1$ is backward when $\mathcal A_1>0$ and forward when $\mathcal A_1<0$ (Castillo-Chavez and Song, Theorem 4.1 and Remark 1).

The source also treats mass-action incidence, $\lambda_h^m=a(1-\alpha_1)\beta_{hv}(\eta_vE_v+I_v)$ and $\lambda_v^m=a(1-\alpha_1)\beta_{vh}(\eta_hE_h+I_h)$ in place of $\lambda_h^c,\lambda_v^c$ (see the Remarks).

## Remarks

The source's claims beyond the statement above. Abboubakar, Kamgang and Tieudjo put $R_c^2=\bigl((\mu_h+\delta)/\mu_h\bigr)^2R_0^2$, where $\mu_h$ is the human natural death rate (arXiv:1509.04919v1, Eq. (11) and Remark 3.1), so that $R_c=R_0$ without disease-induced death (Remark 3.2), and state that if $\mathcal N>1$ and $R_0<R_c<1$, then $\mathcal E_1$ is globally asymptotically stable in the region $G\subset D$ where in addition $N_h\ge\Lambda_h/(\mu_h+\delta)$ (Section 3.1.3, Theorem 3.4). For mass-action incidence and $\mathcal N>1$, they state that $\mathcal E_1$ is globally asymptotically stable in a subregion $D_3\subset D$, on which in particular $S_v$ is at most the adult vector population of $\mathcal E_1$, whenever its reproduction number $R_{0,m}<1$ (Section 3.3.2, Theorem 3.11). They choose the right null vector with $w_{11}>0$ as well as $w_8>0$ (Section 3.2.2, before Theorem 3.6). For the bifurcation direction, the authors compute their test $\Gamma_1>\Gamma_2$ using the eigenvectors they print in Section 3.2.2 (Eq. (15), Theorem 3.6). They identify disease-induced death and nonlinear incidence as causes of backward bifurcation in the models (Lemma 3.3).

## Expansion

1. $\mathcal N$ is the product of the stage-survival probabilities $s/k_5$, $l/k_6$, $\theta/k_7$ and the adult lifetime fecundity $\mu_b/k_8$; the logistic breeding-site terms make the vector equilibrium positive exactly when $\mathcal N>1$.
2. $R_0$ is obtained by the next-generation method at the vector-positive disease-free equilibrium, as the geometric mean of host-to-vector and vector-to-host reproduction numbers.
3. For item 1, the weighted vector total $N_v+\frac{k_8}{\mu_b}E+\frac{k_5k_8}{\mu_bs}L+\frac{k_5k_6k_8}{\mu_bsl}P$ has derivative $\bigl(\theta-\frac{k_5k_6k_7k_8}{\mu_bsl}\bigr)P-\frac{k_8}{K_E}EN_v-\frac{k_5k_8}{\mu_bK_L}EL$, which is at most $0$ when $\mathcal N\le1$. The source proves the global stability of the trivial equilibrium with a linear Lyapunov function built on these weights, with weight $1$ on the host classes (Section 3.1.2, Theorem 3.2, and Appendix C).
4. Under the hypotheses stated in item 4, with $\beta_{hv}$ as bifurcation parameter, the Castillo-Chavez-Song criterion applies, and the sign of the quadratic coefficient $\mathcal A_1$ decides the direction once $\mathcal A_2>0$. At $\mathcal E_1$ the forces of infection have zero derivative in every uninfected class, so $J$ is block lower-triangular with the infected classes $(E_h,I_h,E_v,I_v)$ first, and its uninfected block has all eigenvalues in the open left half-plane. Hence $\mathbf v$ vanishes off the infected classes, and since $\beta_{hv}$ enters only $f_1,f_2,f_3$, $\mathcal A_2=v_3\,a(1-\alpha_1)(S_h^0+\pi V_h^0)(\eta_vw_7+w_8)/N_h^0$. The infected block is an irreducible Metzler matrix, so its null vectors are positive up to sign, and $w_8>0$ with $\mathbf v\cdot\mathbf w=1$ gives $w_7>0$ and $v_3>0$, hence $\mathcal A_2>0$. The source states $\mathcal A_2>0$ after its condition (15) in Section 3.2.2.

## Sources

- H. Abboubakar, J. C. Kamgang, D. Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral diseases*, arXiv:1509.04919v1 (Section 2 model; Theorems 3.1, 3.2, 3.4, 3.5 and 3.6; Remarks 3.1 and 3.2; Theorems 3.10 and 3.11; Lemma 3.3). <https://doi.org/10.48550/arXiv.1509.04919> Published version: Mathematical Biosciences 278 (2016) 100–129, <https://doi.org/10.1016/j.mbs.2016.06.002>.
- C. Castillo-Chavez and B. Song, *Dynamical models of tuberculosis and their applications*, Mathematical Biosciences and Engineering 1(2) (2004), 361–404, <https://doi.org/10.3934/mbe.2004.1.361>: Theorem 4.1 and Remark 1.
