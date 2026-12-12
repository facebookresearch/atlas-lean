# Hammer–Nørskov d-Band Model of Chemisorption Energies

In the two-level Newns–Anderson model of an adsorbate level hybridizing with a narrow d band, the chemisorption energy equals minus twice the height of the empty antibonding level above the Fermi level, so binding strengthens strictly as the d-band center rises toward the Fermi level.

Let $\varepsilon_a<\varepsilon_d$ be the renormalized adsorbate level and the d-band center (the band idealized as one level), $V\neq0$ the adsorbate–d coupling, and $E_F$ the Fermi level of the substrate reservoir; use an orthogonal basis and spin degeneracy 2. The hybridized levels are

$$
E_\pm=\frac{\varepsilon_a+\varepsilon_d}{2}\pm R,\qquad R=\sqrt{\Big(\frac{\varepsilon_d-\varepsilon_a}{2}\Big)^2+V^2},
$$

so $E_-<\varepsilon_a<\varepsilon_d<E_+$. Levels below $E_F$ are doubly occupied and levels above $E_F$ are empty; assume $E_F\notin\{\varepsilon_a,\varepsilon_d,E_-,E_+\}$. The chemisorption energy (zero-temperature change of grand potential) is

$$
\Delta E=2\sum_{i\in\{-,+\}}\min(E_i-E_F,0)-2\sum_{j\in\{a,d\}}\min(\varepsilon_j-E_F,0).
$$

Assume $\varepsilon_a<E_F$, and regard $\Delta E$ as a function of $\varepsilon_d$ at fixed $\varepsilon_a$, $V$, $E_F$.

**(i) Filled d level, empty antibonding level.** If $\varepsilon_d<E_F<E_+$, then $\Delta E=-2(E_+-E_F)<0$ exactly, and

$$
\frac{\partial\,\Delta E}{\partial\varepsilon_d}=-\Big(1+\frac{\varepsilon_d-\varepsilon_a}{2R}\Big)\in(-2,-1),
$$

so the bond strengthens strictly as the d level rises toward $E_F$ (the d-band center rule).

**(ii) Filled antibonding level.** If $E_+<E_F$, then $\Delta E=0$: bonding and antibonding contributions cancel.

**(iii) Empty d level.** If $\varepsilon_d>E_F$, then $\Delta E=-2(E_+-\varepsilon_d)=-2\big(R-\tfrac{\varepsilon_d-\varepsilon_a}{2}\big)<0$, which increases strictly toward $0$ as $\varepsilon_d$ rises, and $\Delta E=-2V^2/(\varepsilon_d-\varepsilon_a)+O\big(V^4/(\varepsilon_d-\varepsilon_a)^3\big)$ as $V\to0$.

Consequently $-\Delta E$ vanishes while the antibonding level is filled, increases strictly in $\varepsilon_d$ while $\varepsilon_d<E_F<E_+$, and decreases strictly once $\varepsilon_d>E_F$; these three regimes occur in this order as $\varepsilon_d$ increases, because $E_+$ is strictly increasing in $\varepsilon_d$.

## Context

The d-band model explains reactivity trends across transition-metal surfaces, for example why gold, whose antibonding adsorbate–d states are filled, binds weakly. Hammer and Nørskov add an orthogonalization (Pauli) repulsion proportional to $(1+f)V^2$, with $f$ the d filling, which the orthogonal-basis model here omits.

## Depends on

None.

## Proof depends on

- [Newns–Anderson Chemisorption Model Exact Adsorbate Green's Function](newns-anderson-chemisorption.md)

## Expansion

The model is the Newns–Anderson Hamiltonian with $\mu_v=V^2\delta_{\varepsilon_d}$, whose split-off levels solve $E-\varepsilon_a-V^2/(E-\varepsilon_d)=0$, giving $E_\pm$ and $E_++E_-=\varepsilon_a+\varepsilon_d$. Each case follows by evaluating the minima in $\Delta E$ and using this trace identity; for example in (i) $\Delta E=2(E_--E_F)-2(\varepsilon_a-E_F)-2(\varepsilon_d-E_F)=-2(E_+-E_F)$. The derivatives use $\partial R/\partial\varepsilon_d=(\varepsilon_d-\varepsilon_a)/(4R)$, and the expansion in (iii) uses $R-\tfrac{\varepsilon_d-\varepsilon_a}{2}=V^2/(R+\tfrac{\varepsilon_d-\varepsilon_a}{2})$. The prerequisites are the eigenvalues of a real symmetric $2\times2$ matrix, zero-temperature occupation bookkeeping, and, for a d band of finite width, the extension of these monotonicity statements to a semi-elliptic chemisorption function.

## Sources

- [B. Hammer, J. K. Nørskov, Why gold is the noblest of all the metals, Nature 376 (1995) 238–240](https://doi.org/10.1038/376238a0)
- [B. Hammer, J. K. Nørskov, Theoretical surface science and catalysis—calculations and concepts, Adv. Catal. 45 (2000) 71–129](https://doi.org/10.1016/S0360-0564%2802%2945013-4)
