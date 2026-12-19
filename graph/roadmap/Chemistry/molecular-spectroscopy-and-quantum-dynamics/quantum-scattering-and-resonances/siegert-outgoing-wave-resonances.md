# Siegert Outgoing-Wave Resonance Theorem

For an exponentially decaying central potential, the poles of the partial-wave S-matrix in the complex momentum plane are exactly the momenta admitting a regular, purely outgoing solution; upper-half-plane poles are bound states, and resonance poles come in pairs $k,-\bar{k}$ in the lower half plane.

Work in units with $\hbar^2/(2m)=1$. Let $V:(0,\infty)\to\mathbb{R}$ satisfy $\int_0^1r|V(r)|\,dr<\infty$ and $|V(r)|\le Ce^{-\mu r}$ for $r\ge1$, with $C,\mu>0$ (if $V$ has compact support, take $\mu=\infty$). Fix $l\ge0$. Let $\Omega=\{k\in\mathbb{C}\setminus\{0\}:|\operatorname{Im}k|<\mu/2\}$. For $\operatorname{Im}k>-\mu/2$ let $f_l(k,r)$ be the Jost solution of

$$
-u''+\left(\frac{l(l+1)}{r^2}+V(r)\right)u=k^2u, \qquad f_l(k,r)=e^{ikr}(1+o(1)) \text{ as } r\to\infty,
$$

let $\varphi_l(k,r)$ be the regular solution with $\varphi_l(k,r)\sim r^{l+1}/(2l+1)!!$ as $r\to0$, and let $F_l(k)=f_l(k,r)\varphi_l'(k,r)-f_l'(k,r)\varphi_l(k,r)$ be the Jost function. Define

$$
S_l(k)=e^{i\pi l}\,\frac{F_l(-k)}{F_l(k)},
$$

which for real $k>0$ equals $e^{2i\delta_l(k)}$. Then:

1. $S_l$ is meromorphic on $\Omega$, and $k_0\in\Omega$ is a pole of $S_l$ if and only if $F_l(k_0)=0$, if and only if the equation at $k=k_0$ has a nonzero solution regular at the origin that equals a multiple of $f_l(k_0,r)$, i.e. is purely outgoing (a Siegert state).

2. The zeros of $F_l$ with $\operatorname{Im}k>0$ lie on the positive imaginary axis, $k_0=i\kappa$ with $\kappa>0$, and correspond exactly to the bound states at energy $-\kappa^2$; $F_l$ has no zeros on the real axis except possibly at $k=0$.

3. $\overline{F_l(-\bar{k})}=F_l(k)$, so zeros in $\{-\mu/2<\operatorname{Im}k<0\}$ with $\operatorname{Re}k\neq0$ occur in pairs $k_0,-\bar{k}_0$. For $k_0$ with $\operatorname{Re}k_0>0>\operatorname{Im}k_0$, the energy $k_0^2=E_r-i\Gamma/2$ has $E_r=(\operatorname{Re}k_0)^2-(\operatorname{Im}k_0)^2$ and $\Gamma=-4\operatorname{Re}k_0\operatorname{Im}k_0>0$, and the Siegert state grows like $e^{|\operatorname{Im}k_0|r}$ in space while $e^{-ik_0^2t}$ decays in modulus like $e^{-\Gamma t/2}$.

## Context

Siegert's outgoing-wave condition defines resonances as complex-energy eigenstates; it is the basis of Gamow-Siegert decaying states, of complex-absorbing-potential and complex-scaling methods, and of lifetime calculations for metastable molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

The exponential bound makes the Volterra integral equation for $f_l(k,\cdot)$ solvable for $\operatorname{Im}k>-\mu/2$, analytic in $k$, so $F_l(k)$ and $F_l(-k)$ are analytic on $\Omega$. Writing $\varphi_l$ as a combination of $f_l(k,\cdot)$ and $f_l(-k,\cdot)$ using $W(f_l(k),f_l(-k))=-2ik$ shows a zero of $F_l(k)$ makes $\varphi_l$ proportional to $f_l(k,\cdot)$, and that $F_l(k)$ and $F_l(-k)$ cannot vanish together for $k\neq0$, so zeros of $F_l(k)$ are genuine poles. Self-adjointness of the radial operator forbids non-real eigenvalues, giving Part 2, and reality of $V$ gives the reflection symmetry. Prerequisites are analytic Volterra theory for Jost solutions, the Wronskian identities, and the self-adjoint realization of the radial operator.

## Sources

- A. J. F. Siegert, On the Derivation of the Dispersion Formula for Nuclear Reactions, Phys. Rev. 56, 750-752 (1939): [doi:10.1103/PhysRev.56.750](https://doi.org/10.1103/PhysRev.56.750)
