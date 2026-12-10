# Finding a sphere from the moving frame

A sphere that fits a space curve to third order at one point need not follow it any further. The Frenet frame distinguishes the two situations: it determines where a centre could lie, and differentiating that candidate tests whether it stays put. A different sphere enters even when the original curve is not spherical: its unit tangent always lies on the unit sphere, where inflections detect zeros of space torsion.

## Expansion

- Let $\gamma$ be a smooth unit-speed curve on an interval, with $\kappa>0$, $\rho=1/\kappa$ and $B'=-\tau N$. If $\gamma$ lies on a sphere with centre $C$ and radius $R$, then $C-\gamma=\rho N+bB$ and $\rho^2+b^2=R^2$. The normal and binormal components obey $\rho'=\tau b$ and $b'=-\tau\rho$ even at zeros of torsion.
- Where $\tau$ is nowhere zero, the curve lies on a sphere if and only if $(\rho'/\tau)'=-\tau\rho$ throughout the interval. Its centre is then $\gamma+\rho N+(\rho'/\tau)B$, and the sphere has radius $R$ if $\rho^2+(\rho'/\tau)^2=R^2$ at one parameter.
- At a single parameter with $\tau\ne0$, the unique sphere having third-order contact has centre $\gamma+\rho N+(\rho'/\tau)B$ and radius $\sqrt{\rho^2+(\rho'/\tau)^2}$. With the centre held fixed, vanishing of the first three derivatives of squared distance gives these coefficients. The distance from $\gamma(s+h)$ to the sphere is then $o(|h|^3)$.
- When $\tau$ is nowhere zero, a constant osculating radius need not give a fixed sphere. For example, a circular helix with $\kappa=\tau=1$ has osculating radius one everywhere, yet a fixed centre would require $b=\rho'/\tau=0$ and $b'=-1$.
- For a smooth closed unit-speed spherical curve of period $L$, curvature is positive and $b=\langle C-\gamma,B\rangle$ is periodic. Consequently $\int_0^L \tau/\kappa\,ds=0$: torsion either vanishes identically or takes both signs. No division by torsion is involved.
- For the unit tangent path $T$ of any positive-curvature space arc, spherical arclength $\sigma$ satisfies $d\sigma/ds=\kappa$. Its unit tangent is $N$, and $dN/d\sigma=-T+(\tau/\kappa)B$. With outward sphere normal $T$ and $T\times N=B$, the signed geodesic curvature of this path is $\tau/\kappa$.
- If the space curve closes smoothly, $\int_0^L T\,ds=0$. Thus the origin belongs to the convex hull of its tangent image. A smooth regular *simple* closed curve on the unit sphere with this convex-hull property has at least four parameter values of vanishing geodesic curvature; this is a spherical inflection theorem, not a bound on the length of the path.
- A smooth closed space curve with positive curvature and everywhere positive torsion must visit some tangent direction twice at distinct parameters modulo its period. Otherwise its spherical tangent path would be simple and have to have an inflection, although $\tau/\kappa>0$ everywhere.
- If a smooth closed space curve has $\kappa>0$ and no parallel tangents at distinct parameter classes, its spherical tangent path is embedded: even equal directions are excluded. The spherical inflection bound then gives at least four distinct parameter classes where $\tau=0$. This does not require the space curve itself to lie on a sphere.

## Depends on

- [The frame and its torsion sign](frame.md)
- [Closure from the mean of the tangent](prescribed-tangent.md)
- [Circular helices with given constant invariants](fixed-slopes.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§5C,E, Exs. 5.8 and 5.13, pp. 50–51; §7F, Ex. 7.23, p. 73; hints pp. 191, 193. These exercises and hints supply the identities on a sphere and the closed-curve applications.
- Ricardo Uribe-Vargas, [*On vertices, focal curvatures and differential geometry of space curves*](https://doi.org/10.1007/s00574-005-0040-4), Bull. Braz. Math. Soc. 36 (2005), 285–307; [open author version](https://arxiv.org/pdf/math/0504132), §1, Cor. 1 and Ex. 4, p. 7 (sphere criterion away from torsion zeros; circular-helix counterexample to constant osculating radius).
- Luiz C. B. da Silva, [*Characterization of spherical and plane curves using rotation minimizing frames*](https://doi.org/10.5269/bspm.49075), Bol. Soc. Paran. Mat. (3) 41 (2023), 1–6: §2, p. 2 (Frenet sign), and §3, Eq. (3.1) and footnote 2, p. 2 (centre, radius and contact condition); [open version, arXiv v5](https://arxiv.org/pdf/1706.01577v5), with the same numbering on pp. 2–3.
- Mohammad Ghomi, *Tangent lines, inflections, and vertices of closed curves*, [Duke Math. J. 162 (2013), 2691–2730](https://doi.org/10.1215/00127094-2381038); [open author version, v4](https://arxiv.org/pdf/1201.1515v4), §1, pp. 2–3, Th. 1.1, inequality (2), and Th. 1.2, inequality (4). For a regular closed space curve with no inflections and no vertices, (2) gives a repeated tangent direction; with no parallel tangents and no inflections, it gives at least four vertices. For a regular embedded spherical loop the singular-point and double-point counts in (4) are both zero. This supplies the global step in the two tangent-direction exercises; their hints do not prove it from total curvature alone.
