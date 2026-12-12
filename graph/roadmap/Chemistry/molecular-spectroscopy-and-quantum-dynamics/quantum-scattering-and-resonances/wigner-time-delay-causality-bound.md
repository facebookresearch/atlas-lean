# Wigner Causality Bound on Time Delay

For a potential vanishing outside radius $a$, the energy derivative of the s-wave phase shift is bounded below by $-a+\sin(2(\delta_0+ka))/(2k)$, so the Wigner time delay can be arbitrarily large but never much more negative than the time $2a/v$ needed to cross the interaction region.

Let $m>0$, $\hbar>0$, and let $V:(0,\infty)\to\mathbb{R}$ satisfy $\int_0^a r|V(r)|\,dr<\infty$ and $V(r)=0$ for $r>a$, where $a>0$. For $k>0$ let $u(k,r)$ be the real solution of

$$
-\frac{\hbar^2}{2m}u''+V(r)u=\frac{\hbar^2k^2}{2m}u, \qquad u(k,0)=0, \qquad u'(k,0)=1,
$$

and define the s-wave phase shift $\delta_0(k)$, continuous in $k$, by $u(k,r)=A(k)\sin(kr+\delta_0(k))$ for $r\ge a$ with $A(k)>0$. Then $\delta_0$ is differentiable on $(0,\infty)$ and for every $k>0$

$$
\frac{d\delta_0}{dk}\ge-a+\frac{\sin\left(2(\delta_0(k)+ka)\right)}{2k}.
$$

Equivalently, with velocity $v=\hbar k/m$ and Wigner time delay $\tau(E)=2\hbar\,d\delta_0/dE$ at $E=\hbar^2k^2/(2m)$,

$$
\tau\ge-\frac{2a}{v}+\frac{\sin\left(2(\delta_0+ka)\right)}{kv}\ge-\frac{2a}{v}-\frac{1}{kv}.
$$

Equality holds for the hard sphere $\delta_0=-ka$.

## Context

Wigner's inequality expresses causality, that the scattered wave cannot leave before the incident wave arrives, and it constrains time delays and phase-shift fits in molecular collisions and in attosecond photoionization delays.

## Depends on

None.

## Proof depends on

None.

## Expansion

Green's identity for two energies gives the monotonicity $\frac{d}{dE}\frac{u(a)}{u'(a)}=\frac{2m}{\hbar^2}\int_0^au^2\,dr/u'(a)^2\ge0$ wherever $u'(a)\neq0$. In the external region $u(a)/u'(a)=\tan(ka+\delta_0)/k$; differentiating in $k$ and multiplying by $k\cos^2(ka+\delta_0)$ turns nonnegativity into the stated inequality. At the isolated energies where $\cos(ka+\delta_0)=0$ one runs the same argument with $u'(a)/u(a)$, which is nonincreasing, or passes to the limit by continuity. Prerequisites are differentiability of the regular solution in the energy parameter, Green's identity on a finite interval, and continuity of $\delta_0$.

## Sources

- E. P. Wigner, Lower Limit for the Energy Derivative of the Scattering Phase Shift, Phys. Rev. 98, 145-147 (1955): [doi:10.1103/PhysRev.98.145](https://doi.org/10.1103/PhysRev.98.145)
