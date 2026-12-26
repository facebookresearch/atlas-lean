# Fixed-endpoint minimum-fuel transfer

Fix the transfer time, the initial and final positions and velocities, and the
initial spacecraft mass $m(0)=m_0>0$. The objective is to maximize the final mass.

For position $r$, velocity $v$ and mass $m$, use the
[bounded-thrust dynamics](bounded-thrust-dynamics.md)

$$
\dot r=v,\qquad \dot v=g(r)+\frac{T}{m}u,\qquad \dot m=-\frac{T}{c}.
$$

Here $g$ is a smooth gravity field and $c>0$ is the constant exhaust speed.
The controls are a unit direction $u$ and a thrust magnitude $0\le T\le T_{\max}$,
where $T_{\max}$ is the thrust bound. The fuel budget keeps $m(t)\ge m_{\mathrm{dry}}>0$
on every admissible trajectory, where $m_{\mathrm{dry}}$ is the dry mass.

## Depends on

- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)

## Expansion

Specify the admissible controls and trajectories, including how the fuel budget
ensures the dry-mass bound. Treat existence of an optimal transfer separately.

## Sources

- M. Rasotto, R. Armellin and P. Di Lizia, [*Multi-Step Optimization Strategy for Fuel-Optimal Orbital Transfer of Low-Thrust Spacecraft*](https://re.public.polimi.it/bitstream/11311/961992/4/RASOA_OA_01-16.pdf), Engineering Optimization 48 (2016), 519–542, accepted manuscript, §§2.1–2.2, 2.4 and 3.1, pp. 3–8, (1)–(4), (10), (19) and (22)–(23): fixed-time boundary data and rendezvous in the two-body model.
- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.4, pp. 191–192, (10.10)–(10.13), for the final-mass objective; §10.5.1, pp. 193–194, thrust bounds and (10.29).
- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §2, p. 3, (3), for the mass equation in terms of thrust and constant exhaust speed.
