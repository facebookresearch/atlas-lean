# Eynard–Orantin spectral curve

This is an analytic version of the regular spectral-curve data; unlike the compact algebraic curves in Eynard and Orantin (2007, §3), the surface need not be compact or connected, and no period normalisation is specified. An Eynard–Orantin spectral curve is a quadruple $(\Sigma, x, y, B)$ consisting of a surface $\Sigma$ with an atlas of charts to $\mathbb C$ (in the cited setting, a Riemann surface), meromorphic functions $x, y$ with simple ramification of $x$ where $dy \ne 0$, and a symmetric fundamental bidifferential $B = \omega_{0,2}$ with a normalized double pole on the diagonal.

Formally, a **(regular) Eynard–Orantin spectral curve** consists of:

1. a topological space $\Sigma$ with an atlas of charts to $\mathbb C$ (not necessarily compact, connected, Hausdorff or second countable, and with no holomorphic compatibility of the charts required, since every condition below is imposed chart by chart over the whole atlas); the Hausdorff, second-countable Riemann surfaces of the cited setting are the special case;
2. two meromorphic functions $x,y\colon\Sigma\to\mathbb P^1$ such that the zero locus $\mathcal R$ of the meromorphic differential $dx$ is finite; at every $a\in\mathcal R$, both $x$ and $y$ are finite and holomorphic in local coordinates, $dx$ has a simple zero, and $dy(a)\ne0$;
3. near each ramification point $a \in \mathcal{R}$, a nontrivial local holomorphic **Galois involution**, unique as a germ at $a$, $\sigma_a \colon U_a \to U_a$ satisfying $x(\sigma_a(z)) = x(z)$ and $\sigma_a(a) = a$;
4. a symmetric meromorphic bidifferential $B(z_1, z_2) = \omega_{0,2}(z_1, z_2) \in H^0(\Sigma \times \Sigma, K_\Sigma \boxtimes K_\Sigma(2\Delta))$ holomorphic away from the diagonal $\Delta \subset \Sigma \times \Sigma$ with local expansion

$$B(z_1, z_2) = \left( \frac{1}{(z_1 - z_2)^2} + O(1) \right) dz_1 \, dz_2 \qquad (z_1 \to z_2).$$

## Remarks

The source's claims beyond the statement above. Eynard and Orantin, §3.2, genus zero, (3-41), give the following expression for the Bergmann kernel of the Riemann sphere: “$\frac{dp\,dq}{(p-q)^2}$”.

## Sources

- B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*, Commun. Number Theory Phys. 1 (2007), §3, (3-1)–(3-2), §§3.1.2, 3.1.5 and 3.1.8 (compact algebraic setting), pp. 347–452, [https://doi.org/10.4310/CNTP.2007.v1.n2.a4](https://doi.org/10.4310/CNTP.2007.v1.n2.a4).
- B. Eynard, *Counting Surfaces*, Progress in Mathematical Physics 70, Birkhäuser, 2016, Chapter 5, §5.1, pp. 187–196, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
