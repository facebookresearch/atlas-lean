# Steenbeck–Krause–Rädler mean-field alpha-effect dynamo theorem

Moffatt and Dormy (2019, Ch. 7, §7.1-7.2, pp. 185-189; Ch. 9, §9.2, pp. 233-236) state that a mean magnetic field governed by the mean-field induction equation with a constant, nonzero alpha-effect and a constant turbulent diffusivity has exact helical modes that grow exponentially at every wavenumber below $|\alpha|/\eta_T$.

Let $\alpha\in\mathbb{R}$ and $\eta_T>0$ be constants. Take as hypothesis that the mean field $\overline{\mathbf{B}}:\mathbb{R}^3\times\mathbb{R}\to\mathbb{R}^3$ obeys the mean-field induction equation:

$$
\partial_t\overline{\mathbf{B}}=\nabla\times(\alpha\overline{\mathbf{B}})+\eta_T\nabla^2\overline{\mathbf{B}},\qquad\nabla\cdot\overline{\mathbf{B}}=0.
$$

Moffatt and Dormy (2019, Ch. 9, §9.2, pp. 233-236) state the following $\alpha^2$-dynamo theorem. Suppose $\alpha\ne0$. For each $\mathbf{k}\in\mathbb{R}^3\setminus\{\mathbf{0}\}$, with $k=|\mathbf{k}|$, there is a nonzero $\hat{\mathbf{B}}\in\mathbb{C}^3$ with $i\mathbf{k}\times\hat{\mathbf{B}}=\mathrm{sgn}(\alpha)\,k\hat{\mathbf{B}}$, and for every such $\hat{\mathbf{B}}$ the helical mode below is an exact solution of the equations above, with the growth rate below:

$$
\overline{\mathbf{B}}=\mathrm{Re}\big[\hat{\mathbf{B}}e^{i\mathbf{k}\cdot\mathbf{x}+pt}\big],\qquad{p}=|\alpha|k-\eta_Tk^2.
$$

Hence every mode with $0<k<|\alpha|/\eta_T$ grows exponentially.

## Remarks

**The source's claims beyond the statement above.**

Moffatt and Dormy (2019, Ch. 7, §7.5, pp. 195-196, and §7.10, pp. 206-209), crediting Steenbeck, Krause and Rädler (1966), derive the hypothesis above by first-order smoothing (not read; unverified). In that derivation the velocity and the magnetic field are split into ensemble means and fluctuations, $\mathbf{u}=\mathbf{u}'$ and $\mathbf{B}=\overline{\mathbf{B}}+\mathbf{b}'$, with zero mean flow; $\mathbf{u}'$ is statistically homogeneous, isotropic and stationary, but not mirror-symmetric; the term $\nabla\times(\mathbf{u}'\times\mathbf{b}'-\overline{\mathbf{u}'\times\mathbf{b}'})$ is dropped from the equation for $\mathbf{b}'$; $\overline{\mathbf{B}}$ varies slowly compared with the correlation length and time of $\mathbf{u}'$; and the fluctuations are taken in the weak-diffusion limit. The derivation gives the mean electromotive force $\boldsymbol{\mathcal{E}}=\overline{\mathbf{u}'\times\mathbf{b}'}$ as:

$$
\boldsymbol{\mathcal{E}}=\alpha\overline{\mathbf{B}}-\beta\nabla\times\overline{\mathbf{B}},\qquad\alpha=-\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\boldsymbol{\omega}'(\mathbf{x},t-\tau)}\,d\tau,\qquad\beta=\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\mathbf{u}'(\mathbf{x},t-\tau)}\,d\tau,
$$

where $\boldsymbol{\omega}'=\nabla\times\mathbf{u}'$, and the mean-field induction equation above with $\eta_T=\eta+\beta$, where $\eta$ is the molecular magnetic diffusivity.

## Depends on

None.

## Proof depends on

None.

## Sources

- Steenbeck, M., Krause, F. and Rädler, K.-H. (1966). Berechnung der mittleren Lorentz-Feldstärke für ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte beeinflußter Bewegung. *Zeitschrift für Naturforschung A* 21(4), pp. 369-376, [DOI:10.1515/zna-1966-0401](https://doi.org/10.1515/zna-1966-0401), credited for the first-order-smoothing derivation of the alpha-effect as presented in Moffatt and Dormy (2019), Ch. 7, §7.5, pp. 195-196 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 7, §7.1-7.2 (pp. 185-189), §7.5 "First-order smoothing" (pp. 195-196) and §7.10 "Lagrangian approach to the weak diffusion limit" (pp. 206-209), and Ch. 9, §9.2 "Free modes of the α²-dynamo" (pp. 233-236), [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
