# Feynman Variational Upper Bound for the Fröhlich Polaron

Feynman's path-integral variational principle with a quadratic retarded trial action gives an explicit upper bound on the Fröhlich polaron ground-state energy for every coupling $\alpha>0$, with weak-coupling expansion $-\alpha-\alpha^{2}/81$ and strong-coupling behavior $-\alpha^{2}/(3\pi)$.

Work in units $\hbar=m=\omega_{\rm LO}=1$. For $\alpha>0$ let $E_0(\alpha)$ be the ground-state energy (infimum of the spectrum) of the Fröhlich Hamiltonian on $L^{2}(\mathbb R^{3})\otimes\mathcal F$,

$$
H_\alpha=\frac{\mathbf p^{2}}{2}+\int_{\mathbb R^{3}}a^{\dagger}_{\mathbf k}a_{\mathbf k}\,d\mathbf k+\frac{\sqrt\alpha}{2^{3/4}\pi}\int_{\mathbb R^{3}}\frac{1}{|\mathbf k|}\left(a_{\mathbf k}e^{i\mathbf k\cdot\mathbf x}+a^{\dagger}_{\mathbf k}e^{-i\mathbf k\cdot\mathbf x}\right)d\mathbf k ,
$$

defined as a quadratic form, where $\mathcal F$ is the bosonic Fock space. For $v>w>0$ set

$$
\Phi(\alpha;v,w)=\frac{3(v-w)^{2}}{4v}-\frac{\alpha v}{\sqrt\pi}\int_0^{\infty}e^{-\tau}\Big[w^{2}\tau+\frac{v^{2}-w^{2}}{v}\left(1-e^{-v\tau}\right)\Big]^{-1/2}d\tau ,
$$

and $E_F(\alpha)=\inf_{v>w>0}\Phi(\alpha;v,w)$.

**Theorem.** For every $\alpha>0$,

$$
E_0(\alpha)\le E_F(\alpha).
$$

Moreover $E_F(\alpha)=-\alpha-\alpha^{2}/81+O(\alpha^{3})$ as $\alpha\to0^{+}$, and $E_F(\alpha)/\alpha^{2}\to-1/(3\pi)$ as $\alpha\to\infty$. Since the exact strong-coupling asymptotics is $E_0(\alpha)/\alpha^{2}\to e_P\approx-0.1085$ (the Pekar constant) and $-1/(3\pi)\approx-0.1061$, the bound is not sharp at strong coupling.

## Context

Feynman's bound remains one of the most accurate all-coupling approximations to the large-polaron energy in polar crystals and ionic solids, and its trial model (an electron coupled harmonically to a fictitious particle) underlies standard estimates of polaron effective masses and mobilities.

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrating out the phonons in the Feynman–Kac representation gives $E_0(\alpha)=-\lim_{T\to\infty}T^{-1}\log Z_T$, where $Z_T$ is a Wiener expectation of $\exp\big(\tfrac{\alpha}{\sqrt2}\int_0^T\!\int_0^t e^{-(t-s)}|\mathbf x_t-\mathbf x_s|^{-1}ds\,dt\big)$. Writing the path measure relative to a Gaussian trial process with retarded quadratic action and applying Jensen's inequality $\langle e^{-\Delta S}\rangle\ge e^{-\langle\Delta S\rangle}$ gives an upper bound on $E_0$ by the trial energy plus the averaged difference of actions, which evaluates in closed form to $\Phi(\alpha;v,w)$. The weak- and strong-coupling statements follow from asymptotic analysis of the minimization over $v,w$, with $v=w$ already giving $-\alpha$. Prerequisites are the Feynman–Kac formula with phonon elimination, existence of the limit defining $E_0$, Gaussian path-integral computations for the trial process, and the asymptotic minimization.

## Sources

- R. P. Feynman, Slow electrons in a polar crystal, Phys. Rev. 97 (1955) 660–665. [doi:10.1103/PhysRev.97.660](https://doi.org/10.1103/PhysRev.97.660)
