# Per-branch transport equations of oxygen and carbon dioxide in a symmetric lung tree

The lung is a symmetric dichotomous tree with a conductive part, generations $i = 0, \dots, G$, and an acinar part of
$H + 1$ further generations, indexed by their local generation $i = 0, \dots, H$. Conductive branches of generation $i$ have length $l_i = l_0 h^i$, radius $r_i = r_0 h^i$ and
lumen area $S_i = \pi r_i^2$ for real $l_0, r_0$, integers $G, H \ge 0$ and a real ratio $h$ (the source takes $l_0, r_0 > 0$ and $0 < h < 1$); all acinar branches have the length $l_A = l_G$, radius $r_A = r_G$
and area $S_A = S_G$. Air is incompressible, so the mean velocities are

$$u_i(t) = \Bigl(\frac{1}{2h^2}\Bigr)^i u_0(t), \qquad u_{A,i}(t) = \frac{u_{A,0}(t)}{2^i}, \qquad u_{A,0} = \Bigl(\frac{1}{2h^2}\Bigr)^G \frac{u_0}{2},$$

where $u_0(t)$ is a given tracheal velocity (the prescribed ventilation pattern). For one gas (oxygen or carbon dioxide) with
diffusion coefficient $D$ in air, the partial pressure $P_i(x, t)$ in a conductive branch of generation $i$ and
$P_{A,i}(x, t)$ in an acinar branch satisfy, for times $t \ge 0$ and a given blood partial pressure $P_{blood}$ (in the source a function of time,
position and gas),

$$\frac{\partial P_i}{\partial t} - D \frac{\partial^2 P_i}{\partial x^2} + u_i(t) \frac{\partial P_i}{\partial x} = 0 \quad (0 \le x \le l_i),$$

$$\frac{\partial P_{A,i}}{\partial t} - D \frac{\partial^2 P_{A,i}}{\partial x^2} + u_{A,i}(t) \frac{\partial P_{A,i}}{\partial x} + \beta\,(P_{A,i} - P_{blood}) = 0 \quad (0 \le x \le l_A),$$

with exchange coefficient $\beta = (2k/r_A)\,\alpha$ and membrane permeability $\alpha = D_{gas,H_2O}\, \sigma_{gas,H_2O} / \tau$,
where $k$ relates the partial pressure of the gas to its concentration in water, $D_{gas,H_2O}$ and $\sigma_{gas,H_2O}$
are the diffusion and solubility coefficients of the gas in water, and $\tau$ is the membrane thickness (the source
takes $D$, $k$, $D_{gas,H_2O}$, $\sigma_{gas,H_2O}$ and $\tau$ positive).

This page states only these per-branch equations, for a given ventilation velocity and a given blood partial pressure.
In the source they are coupled at each bifurcation by a mass balance for the mean partial pressure in a junction volume,
and the tree is closed by an inlet condition at the trachea, a flux condition at the end of the last acinar generation,
algebraic exchange laws for $P_{blood}$ and an initial condition; no problem for the whole tree is stated here.

## Sources

- F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of the Human Lung", *Frontiers in Physiology* 10 (2019), 488, <https://doi.org/10.3389/fphys.2019.00488>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC6498951/>), Section 2.1 (hypotheses), Section 2.2 (geometry and velocity scalings), Section 2.3 (Equations (1)–(3) and the definitions of $\beta$ and $\alpha$). The bifurcation balance (4), the boundary and initial conditions (Section 2.3.5) and the blood exchange closures (Section 2.4) are the source's coupling of the tree and are not stated here.
