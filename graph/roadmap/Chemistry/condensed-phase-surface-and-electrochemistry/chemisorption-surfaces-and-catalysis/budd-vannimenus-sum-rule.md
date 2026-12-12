# Budd–Vannimenus Theorem for Jellium Surfaces

For the exact ground state of semi-infinite jellium, the electrostatic potential energy of an electron at the jellium edge, measured from its bulk value, equals $\bar n\,d\varepsilon/d\bar n$, where $\varepsilon(\bar n)$ is the bulk energy per electron: force balance on the positive background.

Work in Hartree atomic units. Let the positive background have density $n_+(z)=\bar n\,\mathbf{1}_{\{z<0\}}$, uniform in the surface plane, with $\bar n>0$, and let $n(z)$ be the laterally averaged ground-state electron density of the interacting electron system in this background, normalized so that the system is neutral, $\int_{\mathbb{R}}\big(n(z)-n_+(z)\big)dz=0$, with $n(z)\to\bar n$ as $z\to-\infty$ and $n(z)\to0$ as $z\to+\infty$ fast enough that the moments used below converge. Let $\phi(z)$ be the electrostatic potential energy of an electron, solving

$$
\phi''(z)=4\pi\big(n_+(z)-n(z)\big),\qquad \phi'(z)\to0\ \ (z\to\pm\infty),
$$

and let $\varepsilon(\bar n)$ be the ground-state energy per electron of uniform jellium at density $\bar n$, assumed differentiable. Then

$$
\phi(0)-\phi(-\infty)=\bar n\,\frac{d\varepsilon}{d\bar n}(\bar n).
$$

Equivalently, the electrostatic force per unit area exerted on the background, $\bar n\,[\phi(0)-\phi(-\infty)]$, equals the bulk pressure $\bar n^2\,d\varepsilon/d\bar n$ of the uniform electron gas. The same identity holds within Kohn–Sham theory for any local or semilocal exchange-correlation approximation, provided $\varepsilon$ is computed with the same approximation.

## Context

The Budd–Vannimenus theorem is one of the few exact constraints on the metal surface electron density, and is used to test approximate density-functional treatments of surfaces and work functions. Its sign change with density, positive for high-density metals and negative at low density, reflects the change in sign of the bulk electron-gas pressure.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof combines two force balances. First, the exact ground state satisfies the quantum force-balance (stress-tensor) identity $\frac{d}{dz}\Pi(z)=-n(z)\phi'(z)$, where $\Pi$ is the $zz$ component of the kinetic plus exchange-correlation stress; since $\Pi(+\infty)=0$ and $\Pi(-\infty)$ is the bulk pressure $\bar n^2\varepsilon'(\bar n)$ (the Hartree part vanishes in the neutral bulk), integration gives $\int n\phi'\,dz=\bar n^2\varepsilon'(\bar n)$. Second, the electrostatic self-force of a neutral planar distribution vanishes: $\int(n_+-n)\phi'\,dz=\frac{1}{8\pi}\big[(\phi')^2\big]_{-\infty}^{+\infty}=0$ by Poisson's equation. Hence $\int n\phi'\,dz=\int n_+\phi'\,dz=\bar n[\phi(0)-\phi(-\infty)]$, which is the theorem after dividing by $\bar n$. The prerequisites are the quantum stress-tensor (virial-type) force-balance theorem for the interacting ground state, the identification of the asymptotic bulk stress with the thermodynamic pressure of uniform jellium, and decay of the density and field away from the surface.

## Sources

- [H. F. Budd, J. Vannimenus, Surface forces and the jellium model, Phys. Rev. Lett. 31 (1973) 1218–1221](https://doi.org/10.1103/PhysRevLett.31.1218)
