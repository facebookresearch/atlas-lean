# One-dimensional pulmonary arterial network equations

Fix a finite nonempty tree of vessels with one inlet vessel. Each vessel $v$ runs downstream from $x=0$ to $x=L_v>0$ and either ends at an outlet or splits into two distinct daughter vessels. On $[0,L_v]\times J$, where $J\subseteq\mathbb R$ is a nonempty open time interval, let $A_v>0$, $q_v$, and $p_v$ be continuously differentiable real fields giving cross-sectional area, downstream volumetric flow, and pressure. Set $r_v=\sqrt{A_v/\pi}$. Let $\rho,\mu,\delta>0$ be fixed blood density, viscosity, and boundary-layer thickness, respectively. In the interior of each vessel the fields satisfy

$$\partial_t A_v+\partial_x q_v=0,\qquad \partial_t q_v+\partial_x(q_v^2/A_v)+\frac{A_v}{\rho}\partial_x p_v=-\frac{2\pi\mu r_v}{\rho\delta}\frac{q_v}{A_v}.$$

For each vessel let $r_{0,v}>0$ be its constant reference radius, $A_{0,v}=\pi r_{0,v}^2$, and $\chi_v>0$ its stiffness. Choose one wall law throughout the network:

$$p_v=\frac43\chi_v\left(\sqrt{A_v/A_{0,v}}-1\right)\quad\text{or}\quad p_v=\chi_v\tan\!\left(\frac{\pi}{\gamma}(A_v/A_{0,v}-1)\right).$$

In the second law, $\gamma>0$ is a common constant, and the cosine of the displayed tangent argument is required to be nonzero wherever the law is imposed. Stiffness can be common to the vessels or prescribed by $\chi_v=f_1\exp(f_2r_{0,v})+f_3$ with common real constants $f_1,f_2,f_3$ chosen to give positive stiffness. The first wall law also admits separate positive stiffness parameters for each vessel.

Let $v_*$ be the inlet vessel and let $Q_{\mathrm{in}}:J\to\mathbb R$ be the supplied measured flow waveform. Prescribe $q_{v_*}(0,t)=Q_{\mathrm{in}}(t)$ for every $t\in J$. If vessel $v$ has daughters $d_1,d_2$, impose for every $t\in J$

$$p_v(L_v,t)=p_{d_1}(0,t)=p_{d_2}(0,t),\qquad q_v(L_v,t)=q_{d_1}(0,t)+q_{d_2}(0,t).$$

At each terminal vessel $j$, impose the three-element Windkessel outflow condition on the traces $p_j(L_j,\cdot)$ and $q_j(L_j,\cdot)$. For given real nominal parameters $(R_{01}^j,R_{02}^j,C_0^j)$ and real scales $\psi_1,\psi_2,c$ shared by all terminal vessels, use $R_1^j=\psi_1R_{01}^j$, $R_2^j=\psi_2R_{02}^j$, and $C^j=cC_0^j$, with $R_2^j,C^j>0$. These equations specify constraints on the fields; they do not assert existence or uniqueness.

## Depends on

- [Three-element Windkessel outflow condition](three-element-windkessel-outflow.md)

## Proof depends on

None.

## Sources

- L. M. Paun, M. J. Colebank, M. S. Olufsen, N. A. Hill and D. Husmeier, "Assessing model mismatch and model selection in a Bayesian uncertainty quantification analysis of a fluid-dynamics model of pulmonary blood circulation", Journal of the Royal Society Interface 17(173) (2020), 20200886, doi:10.1098/rsif.2020.0886, Section 3.1, equations (3.1) and (3.3)–(3.7) and the inlet prescription immediately before (3.6); Section 3.2, equation (3.8); Section 3.3, Table 1.
