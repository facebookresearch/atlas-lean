# Convection-diffusion model of oxygen and carbon dioxide transport in a symmetric lung tree

The lung is a symmetric dichotomous tree with a conductive part, generations $i = 0, \dots, G$, and an acinar part of
$H + 1$ further generations. Conductive branches of generation $i$ have length $l_i = l_0 h^i$, radius $r_i = r_0 h^i$ and
lumen area $S_i = \pi r_i^2$ for $l_0, r_0 > 0$, integers $G, H \ge 0$ and a ratio $0 < h < 1$; all acinar branches have the length $l_A = l_G$, radius $r_A = r_G$
and area $S_A = S_G$. Air is incompressible, so the mean velocities are

$$u_i(t) = \Bigl(\frac{1}{2h^2}\Bigr)^i u_0(t), \qquad u_{A,i}(t) = \frac{u_{A,0}(t)}{2^i}, \qquad u_{A,0} = \Bigl(\frac{1}{2h^2}\Bigr)^G \frac{u_0}{2},$$

where $u_0(t)$ is the tracheal velocity of the prescribed ventilation pattern. For one gas (oxygen or carbon dioxide) with
diffusion coefficient $D > 0$ in air, the partial pressure $P_i(x, t)$ in a conductive branch of generation $i$ and
$P_{A,i}(x, t)$ in an acinar branch satisfy

$$\frac{\partial P_i}{\partial t} - D \frac{\partial^2 P_i}{\partial x^2} + u_i(t) \frac{\partial P_i}{\partial x} = 0 \quad (0 \le x \le l_i),$$

$$\frac{\partial P_{A,i}}{\partial t} - D \frac{\partial^2 P_{A,i}}{\partial x^2} + u_{A,i}(t) \frac{\partial P_{A,i}}{\partial x} + \beta\,(P_{A,i} - P_{blood}) = 0 \quad (0 \le x \le l_A),$$

with exchange coefficient $\beta = (2k/r_A)\,\alpha$ and membrane permeability $\alpha = D_{gas,H_2O}\, \sigma_{gas,H_2O} / \tau$,
where $k$ relates the partial pressure of the gas to its concentration in water, $D_{gas,H_2O}$ and $\sigma_{gas,H_2O}$
are the diffusion and solubility coefficients of the gas in water, and $\tau > 0$ is the membrane thickness; $k$,
$D_{gas,H_2O}$ and $\sigma_{gas,H_2O}$ are positive (page restriction). At each
bifurcation of generation $i$, the mean partial pressure $P_{bif,i}$ in a junction volume
$V_{bif,i} = \pi (r_i^3/2 + r_{i+1}^3)$ satisfies the mass balance

$$V_{bif,i} \frac{dP_{bif,i}}{dt} = S_i\Bigl(u_i P_i(l_i, t) - D \frac{\partial P_i}{\partial x}(l_i, t)\Bigr) - 2 S_{i+1}\Bigl(u_{i+1} P_{i+1}(0, t) - D \frac{\partial P_{i+1}}{\partial x}(0, t)\Bigr),$$

and analogously at the acinar bifurcations. The boundary conditions are $P_0(0, t) = P_{air}$ at the tracheal inlet and

$$-D \frac{\partial P_{A,H}}{\partial x}(l_A, t) = \alpha k\,\bigl(P_{A,H}(l_A, t) - P_{blood}\bigr)$$

at the end of the last acinar generation. The blood partial pressure $P_{blood}$ is given by algebraic exchange laws taken
from earlier work (oxygen binding to hemoglobin through a Hill function, carbon dioxide through plasma and bicarbonate),
with an effective arterial oxygen pressure fitted to a resting respiratory exchange ratio; these closures are inputs of
the model and are not restated here.

## Depends on

## Proof depends on

## Sources

- F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of the Human Lung", *Frontiers in Physiology* 10 (2019), 488, <https://doi.org/10.3389/fphys.2019.00488>; open-access full text of the published article (PubMed Central JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6498951/>, Section 2.1 (hypotheses), Section 2.2 (geometry and velocity scalings), Section 2.3 (Equations (1)–(3), the bifurcation balance (4) with $V_{bif,i}$, boundary conditions) and Section 2.4 (blood exchange closures, taken from earlier work, and the effective arterial pressure). The acinar bifurcation balance is stated in the source only for the conductive generations; "analogously" here means the same balance with acinar areas and velocities, which the source's solution procedure implies but does not print.
