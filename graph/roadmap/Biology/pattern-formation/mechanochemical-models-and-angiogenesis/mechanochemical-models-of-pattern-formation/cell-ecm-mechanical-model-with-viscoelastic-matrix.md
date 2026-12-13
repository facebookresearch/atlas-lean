# Cell–ECM mechanical model with a linear viscoelastic constitutive law

**Constitutive laws.** In one space dimension let $\sigma(t,x)$ be stress and $\varepsilon(t,x)$ strain. The generic four-parameter linear viscoelastic law is

$$a_2\partial_{tt}\sigma+a_1\partial_t\sigma+a_0\sigma=b_2\partial_{tt}\varepsilon+b_1\partial_t\varepsilon+b_0\varepsilon,\qquad a_i,b_i\ge0,$$

written $\mathcal L_a[\sigma]=\mathcal L_b[\varepsilon]$ with $\mathcal L_a=a_2\partial_{tt}+a_1\partial_t+a_0$ and $\mathcal L_b=b_2\partial_{tt}+b_1\partial_t+b_0$. It contains the linear elastic law $\sigma=E\varepsilon$, the viscous law $\sigma=\eta\partial_t\varepsilon$, Kelvin–Voigt $\sigma=E\varepsilon+\eta\partial_t\varepsilon$, Maxwell $\frac1E\partial_t\sigma+\frac\sigma\eta=\partial_t\varepsilon$, the standard linear solid $\frac1{E_2}\partial_t\sigma+\frac1\eta\bigl(1+\frac{E_1}{E_2}\bigr)\sigma=\partial_t\varepsilon+\frac{E_1}\eta\varepsilon$ and the Jeffrey model $\bigl(1+\frac{\eta_1}{\eta_2}\bigr)\partial_t\sigma+\frac E{\eta_2}\sigma=\eta_1\partial_{tt}\varepsilon+E\partial_t\varepsilon$.

**Model.** On $x\in[\ell,L]$ let $n(t,x)$ and $\rho(t,x)$ be normalized cell and ECM densities and $u(t,x)$ the displacement of the cell–ECM continuum. Cells diffuse with motility $D>0$, move up ECM gradients with haptotactic sensitivity $\alpha>0$, are advected with velocity $\partial_tu$, and grow logistically with rate $r>0$; the ECM is advected:

$$\partial_tn=\partial_x\bigl[D\partial_xn-n(\alpha\partial_x\rho+\partial_tu)\bigr]+rn(1-n),\qquad \partial_t\rho=-\partial_x(\rho\,\partial_tu).$$

At low Reynolds number the force balance is $\partial_x(\sigma_c+\sigma_m)+\rho F=0$, with cell traction stress, external tethering force and matrix stress

$$\sigma_c=\frac{\tau n}{1+\lambda n^2}\bigl(\rho+\beta\partial_{xx}\rho\bigr),\qquad F=-su,\qquad \mathcal L_a[\sigma_m]=\mathcal L_b[\partial_xu],$$

where $\tau>0$ is the mean traction per cell, $\lambda\ge0$ the contact inhibition of traction, $\beta$ the long-range traction constant and $s>0$ the elastic modulus of the substratum. Applying $\mathcal L_a$ to the force balance closes the system:

$$\mathcal L_b[\partial_{xx}u]=\mathcal L_a\Bigl[s\rho u-\partial_x\Bigl(\frac{\tau n}{1+\lambda n^2}(\rho+\beta\partial_{xx}\rho)\Bigr)\Bigr],$$

with the following boundary conditions:

$$n(t,\ell)=n(t,L),\quad \partial_xn(t,\ell)=\partial_xn(t,L),\quad \rho(t,\ell)=\rho(t,L),\quad \partial^2_{xx}\rho(t,\ell)=\partial^2_{xx}\rho(t,L),\quad u(t,\ell)=u(t,L),\quad \partial_xu(t,\ell)=\partial_xu(t,L),\qquad\text{for all } t\in[0,T].$$

## Remarks

The source says of these boundary conditions: "Here, the conditions on the derivatives of $n$, $\rho$ and $u$ ensure that the fluxes in Eqs. (10) and (11), and the overall stress $(\sigma_m+\sigma_c)$ in Eq. (16), are periodic on the boundary, i.e. they ensure that $[D\partial_xn-n(\alpha\partial_x\rho+\partial_tu)]_{x=\ell}=[D\partial_xn-n(\alpha\partial_x\rho+\partial_tu)]_{x=L}$, $[n\partial_tu]_{x=\ell}=[n\partial_tu]_{x=L}$, $\bigl[\tau\frac{n}{(1+\lambda^2)}(\rho+\beta\partial^2_{xx}\rho)+\sigma_m\bigr]_{x=\ell}=\bigl[\tau\frac{n}{(1+\lambda^2)}(\rho+\beta\partial^2_{xx}\rho)+\sigma_m\bigr]_{x=L}$, for all $t\in[0,T]$, with $\sigma_m$ given as a function of $\partial_xu$ in Eq. (14), according to the selected constitutive model" (Section 3.4). This fails for the cell flux under every constitutive law, and for the overall stress under the laws with memory (Maxwell, standard linear solid, Jeffrey); see the Expansion.

## Expansion

The elimination uses that $\mathcal L_a$ commutes with $\partial_x$, so $\mathcal L_a[\partial_x\sigma_m]=\partial_x\mathcal L_b[\partial_xu]=\mathcal L_b[\partial_{xx}u]$. Solid-like laws (elastic, Kelvin–Voigt, standard linear solid) have no permanent set; fluid-like ones (viscous, Maxwell, Jeffrey) allow unbounded creep. The coupling that can produce patterns is mechanical: traction compacts the matrix, compaction raises local matrix density, which raises traction and attracts cells by haptotaxis. Compare the purely chemical route of [Turing instability](../../turing-instability-and-diffusion-driven-patterns/turing-patterns-and-diffusion-driven-instability/README.md).

Derived here, not stated in the source: the boundary conditions above do not make the cell flux periodic, whatever the constitutive law. On $[0,1]$ the fields $n=1$, $u=0$, $\rho=1+x(1-x)$ satisfy them, but $\partial_x\rho$ takes the values $1$ and $-1$ at the two ends, so the haptotactic flux $n\alpha\partial_x\rho$ differs there. Nor, for a law with memory, do they make the overall stress periodic. With $\sigma_c$ equal at the two ends, as the boundary conditions give, the force balance gives $\sigma_m(t,L)-\sigma_m(t,\ell)=J(t)$ with $J(t)=\int_\ell^L s\rho u\,dx$, and applying $\mathcal L_a$ at the two ends gives $\mathcal L_a[J]=0$, since $\partial_xu$ is equal there; so $J=0$ for the elastic, viscous and Kelvin–Voigt laws, where $\mathcal L_a$ is the identity, but for the others $J$ is fixed only by its initial data. Since $u(t,\ell)=u(t,L)$ for all $t$, $\partial_tu$ is equal at the two ends, so with $n$ and $\rho$ equal there the second equality and the ECM flux $\rho\,\partial_tu$ hold at the ends; $J=0$ gives the overall stress equality for the elastic, viscous and Kelvin–Voigt laws. For the Maxwell law, $n=1$, $\rho=\rho_0$, $u=g_0e^{-Et/\eta}$ and $\sigma_m=(s\rho_0g_0x+h_0)e^{-Et/\eta}$ satisfy both transport equations, the force balance with $\sigma_c$ constant, the Maxwell law, the closed equation and the boundary conditions, while $J(t)=s\rho_0g_0(L-\ell)e^{-Et/\eta}\ne0$ for $g_0\ne0$; the same fields with $e^{-(E_1+E_2)t/\eta}$ (standard linear solid) or $e^{-Et/(\eta_1+\eta_2)}$ (Jeffrey) in place of $e^{-Et/\eta}$ do the same. If $n$, $\rho$ and $u$ are periodic in $x$ with period $L-\ell$, so that the problem is posed on a circle of length $L-\ell$, both fluxes are periodic whatever the law; the Maxwell fields above are periodic, so the overall stress still need not be, and it is periodic when $\sigma_m$ is periodic as well.

## Sources

- C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, *Mechanical models of pattern and form in biological tissues: the role of stress–strain constitutive equations*, Bulletin of Mathematical Biology 83 (2021), <https://doi.org/10.1007/s11538-021-00912-5> (PMCID: PMC8154836). Section 2.2, equations (1)–(9) and Table 1; Section 3, equations (10)–(17), with the boundary conditions and the sentence on what they ensure in Section 3.4; the model follows Murray, Oster and coworkers (1983, 1988) as cited there.
