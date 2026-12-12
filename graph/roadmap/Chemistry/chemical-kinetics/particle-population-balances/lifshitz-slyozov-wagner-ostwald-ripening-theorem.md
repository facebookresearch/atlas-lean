# Lifshitz–Slyozov–Wagner Ostwald ripening coarsening theorem

In the Lifshitz–Slyozov–Wagner model of Ostwald ripening the mean particle radius grows like $(4\alpha t/9)^{1/3}$ along the classical self-similar solution, whose profile has compact support; initial data behaving like a finite power of the distance to the largest radius never approach it, and some data approach no self-similar profile.

Let $\alpha>0$ (physically $\alpha=Dc_\infty V_m\ell_c$, with diffusivity $D$, equilibrium solubility $c_\infty$, molar volume $V_m$ and capillary length $\ell_c=2\gamma V_m/(R_gT)$). Let $f(t,R)\ge0$ be the number density of particles of radius $R>0$, with $0<\int_0^\infty f(t,R)\,dR<\infty$ and $\int_0^\infty R^3f(t,R)\,dR<\infty$. The LSW equations are

$$\partial_tf+\partial_R\bigl(v(t,R)f\bigr)=0,\qquad v(t,R)=\frac{\alpha}{R}\Bigl(\frac1{\bar R(t)}-\frac1R\Bigr),\qquad\bar R(t)=\frac{\int_0^\infty Rf(t,R)\,dR}{\int_0^\infty f(t,R)\,dR},$$

understood in the weak (measure-valued) sense, with particles removed when they reach $R=0$. The choice of $\bar R$ makes the total volume $\int R^3f\,dR$ constant in time, while the number of particles is nonincreasing.

*Theorem.* (1) (Lifshitz–Slyozov, Wagner) The equations admit self-similar solutions $f(t,R)=\bar R(t)^{-4}F(R/\bar R(t))$ with $F$ supported in a bounded interval; the exponent $4$ is forced by conservation of $\int_0^\infty R^3f\,dR=\int_0^\infty z^3F(z)\,dz$. Among them is a distinguished solution with

$$\bar R(t)^3=\bar R(0)^3+\frac49\,\alpha\,t,$$

whose profile $F_*$ is positive and smooth on $(0,\tfrac32)$, vanishes on $[\tfrac32,\infty)$ (so the largest particle has radius $\tfrac32\bar R(t)$), and decays to $0$ faster than any power of $\tfrac32-z$ as $z\uparrow\tfrac32$. The other members of the family have the same support behavior but vanish only like a power of the distance to the edge, and their mean radius grows like $t^{1/3}$ with a different constant. (2) (Niethammer–Pego) The long-time behavior is not universal. Let $f(0,\cdot)$ have compact support with maximal radius $R_{\max}$. (a) If the initial distribution behaves like a finite power of $R_{\max}-R$ near $R_{\max}$, then the rescaled distributions $R\mapsto f(t,R\bar R(t))$ cannot converge to the classical profile $F_*$. (b) For the one-parameter family of power-law self-similar profiles, necessary conditions on the initial behavior near $R_{\max}$ for weak convergence of the rescaled distributions to a given member are derived, together with criteria under which this weak convergence holds. (c) There are compactly supported initial data whose rescaled distributions do not converge to any single self-similar profile.

## Context

Graduate materials chemistry and applied analysis. LSW theory predicts the cube-root coarsening law and a universal size distribution; the rigorous analysis shows that the cube-root law is robust while the shape of the limiting distribution depends on the initial tail.

## Depends on

- [Continuum population balances](continuum-population-balances.md)

## Proof depends on

None.

## Expansion

Rescale by $z=R/\bar R$ and logarithmic time $s=\ln\bar R$; characteristics satisfy $\dot z=\phi(z)$ with $\phi$ determined by the LSW velocity and the growth rate of $\bar R^3$. Self-similar solutions require $\phi\le0$ on the support with a zero at its right end; the double root of $\phi$ at $z=\tfrac32$ gives the classical profile with essential-singularity contact, simple roots give the power-law family. Niethammer and Pego prove convergence and nonconvergence by transforming to the cumulative volume distribution, for which the dynamics is a time change of an explicitly solvable transport, and comparing tails at the maximal radius. Missing prerequisites: measure-valued weak solutions of nonlocal transport equations, characteristic flows with removal at the boundary $R=0$, and regular variation of distribution tails.

## Sources

- I. M. Lifshitz and V. V. Slyozov, *The kinetics of precipitation from supersaturated solid solutions*, Journal of Physics and Chemistry of Solids 19 (1961), no. 1–2, 35–50, doi:10.1016/0022-3697(61)90054-3.
- C. Wagner, *Theorie der Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*, Zeitschrift für Elektrochemie, Berichte der Bunsengesellschaft für physikalische Chemie 65 (1961), no. 7–8, 581–591, doi:10.1002/bbpc.19610650704.
- B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902, doi:10.1023/a:1004546215920.
