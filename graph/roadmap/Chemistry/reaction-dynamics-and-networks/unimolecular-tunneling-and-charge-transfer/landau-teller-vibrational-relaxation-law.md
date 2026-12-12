# Landau–Teller Vibrational Relaxation Temperature Law

For collisional de-excitation of a harmonic oscillator by an exponential repulsion, thermally averaging the adiabatic transition probability gives $\ln\langle P_{10}\rangle\sim-3(\theta'/T)^{1/3}$ at low temperature, so the logarithm of the vibrational relaxation time is asymptotically linear in $T^{-1/3}$.

Let the oscillator have angular frequency $\omega>0$, let the collision partners have reduced mass $\mu>0$ and interact through a repulsion with range parameter $a>0$, and let $v>0$ be the relative collision speed. Assume the single-collision de-excitation probability has the adiabatic form

$$
P_{10}(v)=C(v)\exp\!\Big(-\frac{2\pi\omega a}{v}\Big),
$$

where $C$ is continuous and positive on $(0,\infty)$ with $c_1(v+v^{-1})^{-p}\le C(v)\le c_2(v+v^{-1})^{p}$ for constants $c_1,c_2>0$ and $p\ge 0$ (this is the large-$\omega a/v$ form obtained in first-order perturbation theory for a head-on collision with $V\propto e^{-r/a}$). Average over the collision-speed density $w_T(v)\propto v^{j}e^{-\mu v^2/(2k_BT)}$ on $(0,\infty)$ with fixed $j\ge 0$, and define

$$
\theta'=\frac{\pi^2\mu\omega^2a^2}{2k_B}.
$$

**Statement.** (i) As $T\to 0^+$ (equivalently $\theta'/T\to\infty$),

$$
\ln\langle P_{10}\rangle_T=-3\Big(\frac{\theta'}{T}\Big)^{1/3}+O\big(\ln(\theta'/T)\big),
$$

the dominant speeds concentrating at $v_*=(2\pi\omega a\,k_BT/\mu)^{1/3}$.

(ii) If the vibrational relaxation time is $\tau_{\mathrm{vib}}=\big[Z\langle P_{10}\rangle_T(1-e^{-\hbar\omega/(k_BT)})\big]^{-1}$ with collision rate $Z>0$ depending at most polynomially on $T$, as in the harmonic-oscillator master equation, then $\ln\tau_{\mathrm{vib}}=3(\theta'/T)^{1/3}+O(\ln(\theta'/T))$, i.e. $\ln\tau_{\mathrm{vib}}$ is linear in $T^{-1/3}$ to leading order.

## Context

The Landau–Teller law and its Schwartz–Slawsky–Herzfeld refinement govern vibrational–translational energy transfer in gases, which controls activation in unimolecular reactions, shock-wave relaxation and gas lasers. The $T^{-1/3}$ dependence is the characteristic experimental signature of vibrational relaxation.

## Depends on

- [Montroll–Shuler Harmonic-Oscillator Relaxation Theorem](montroll-shuler-oscillator-relaxation.md)

## Proof depends on

- [Montroll–Shuler Harmonic-Oscillator Relaxation Theorem](montroll-shuler-oscillator-relaxation.md)

## Expansion

The exponent $f(v)=\mu v^2/(2k_BT)+2\pi\omega a/v$ has a unique minimum at $v_*$, where $f(v_*)=\tfrac32\big((2\pi\omega a)^2\mu/(k_BT)\big)^{1/3}=3(\theta'/T)^{1/3}$, and Laplace's method gives the stated logarithmic asymptotics because the polynomial factors $C(v)$ and $v^j$ only contribute logarithmic corrections. Part (ii) combines this with the Montroll–Shuler single relaxation rate $\kappa(1-e^{-\theta})$, $\kappa=Z\langle P_{10}\rangle$. The adiabatic exponential form itself comes from the Fourier transform of the collision force $\propto\mathrm{sech}^2(vt/(2a))$, whose transform decays like $e^{-\pi\omega a/v}$; rigorous proof that step needs first-order time-dependent perturbation theory and the classical trajectory for exponential repulsion. Laplace's method with polynomially bounded prefactors is the main analytic prerequisite.

## Sources

- [R. N. Schwartz, Z. I. Slawsky and K. F. Herzfeld, Calculation of vibrational relaxation times in gases, J. Chem. Phys. 20 (1952) 1591–1599](https://doi.org/10.1063/1.1700221)
