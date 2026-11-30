# Growth of the curvature density parameter

In a Friedmann universe with spatial curvature $k \neq 0$, the deviation of the density parameter from one is $\Omega - 1 = k/\dot a^2$. Its magnitude grows whenever the expansion decelerates and shrinks whenever it accelerates, which is the flatness problem and its inflationary resolution.

Let $G > 0$, $k \in \mathbb{R}$, and let $a \colon I \to (0, \infty)$ be $C^2$ with $\dot a > 0$ on an open interval $I$, and $\rho \colon I \to (0, \infty)$, satisfying the Friedmann equation $H^2 = \tfrac{8\pi G}{3}\rho - k/a^2$ with $H = \dot a/a$, as obtained for dust in the [Newtonian derivation](newtonian-derivation-of-the-friedmann-equation.md). Let $\rho_c = 3H^2/(8\pi G)$ and $\Omega = \rho / \rho_c$.

1. $\Omega - 1 = \dfrac{k}{a^2 H^2} = \dfrac{k}{\dot a^2}$ on $I$. In particular the sign of $\Omega - 1$ is the sign of $k$ at all times.
2. $\dfrac{d}{dt}(\Omega - 1) = -\dfrac{2k\, \ddot a}{\dot a^3}$. Hence, for $k \neq 0$, $|\Omega - 1|$ is strictly increasing on any subinterval where $\ddot a < 0$ and strictly decreasing on any subinterval where $\ddot a > 0$.
3. If $k \neq 0$, then for $t_1, t_2 \in I$, $\dfrac{|\Omega(t_2) - 1|}{|\Omega(t_1) - 1|} = \Big(\dfrac{\dot a(t_1)}{\dot a(t_2)}\Big)^2$.
4. If on $[t_1, t_2]$ the Hubble rate is constant, $H \equiv H_0 > 0$, then $|\Omega(t_2) - 1| = e^{-2N} |\Omega(t_1) - 1|$ with $N = H_0(t_2 - t_1) = \ln(a(t_2)/a(t_1))$ the number of e-folds.

When the curvature term is small, the expansion is close to $a \propto t^{1/2}$ in a radiation era and $a \propto t^{2/3}$ in a matter era, and part 3 then makes $|\Omega - 1|$ grow roughly like $t$ and $t^{2/3}$ respectively; these rates are approximations, since those power laws solve the Friedmann equation exactly only for $k = 0$.

## Depends on

- [Newtonian derivation of the Friedmann equation](newtonian-derivation-of-the-friedmann-equation.md): the Friedmann equation assumed in the statement

## Proof depends on

None.

## Expansion

Part 1 divides the Friedmann equation by $H^2$. Part 2 differentiates $k\dot a^{-2}$. Part 3 is part 1 at two times. Part 4: $\dot a = H_0 a$ and $a(t_2) = a(t_1) e^{N}$. The relativistic Friedmann equation with pressure gives $\ddot a/a = -\tfrac{4\pi G}{3}(\rho + 3p)$, so deceleration is equivalent to $\rho + 3p > 0$; stating that equivalence needs the continuity equation of a perfect fluid, which a further page would add.

## Sources

- A. H. Guth, "Inflationary universe: A possible solution to the horizon and flatness problems", *Physical Review D* 23 (1981), 347–356. [doi:10.1103/PhysRevD.23.347](https://doi.org/10.1103/PhysRevD.23.347)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 9, "Inflation". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-9)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2009), lecture 8, "Big omega". [lecture page](https://theoreticalminimum.com/courses/cosmology/2009/winter/lecture-8)
