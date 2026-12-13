# Lifshitz–Slyozov–Wagner Ostwald ripening coarsening theorem

The Lifshitz–Slyozov–Wagner equations of Ostwald ripening have a one-parameter family of self-similar solutions with compactly supported profiles, the classical one with mean radius growing like $(\bar R(0)^3+\tfrac49\alpha t)^{1/3}$; for compactly supported initial data, the initial distribution of the largest particles decides which self-similar profile, if any, the rescaled solution approaches.

Let $\alpha>0$ (physically $\alpha=Dc_\infty V_m\ell_c$, with diffusivity $D$, equilibrium solubility $c_\infty$, molar volume $V_m$ and capillary length $\ell_c=2\gamma_sV_m/(R_gT)$, $\gamma_s$ the surface tension). Let $f(t,R)\ge0$ be the number density of particles of radius $R>0$, with $0<\int_0^\infty f(t,R)\,dR<\infty$ and $\int_0^\infty R^3f(t,R)\,dR<\infty$. The LSW equations are

$$\partial_tf+\partial_R\bigl(v(t,R)f\bigr)=0,\qquad v(t,R)=\frac{\alpha}{R}\Bigl(\frac1{\bar R(t)}-\frac1R\Bigr),\qquad\bar R(t)=\frac{\int_0^\infty Rf(t,R)\,dR}{\int_0^\infty f(t,R)\,dR},$$

understood in the weak (measure-valued) sense, with particles removed when they reach $R=0$. The choice of $\bar R$ (the mean radius, which is also the critical radius at which $v$ changes sign) makes the total volume $\int R^3f\,dR$ constant in time, while the number of particles is nonincreasing.

*Theorem.* (1) (Self-similar solutions; Lifshitz–Slyozov, Wagner, and Niethammer–Pego, Section 4.) For each $\gamma\in(0,\tfrac49]$ let $z_\gamma$ be the smallest positive root of

$$\gamma z^3-3z+3=0 ;$$

for $\gamma=\tfrac49$ it is the double root $z_{4/9}=\tfrac32$, and for $\gamma\in(0,\tfrac49)$ it is a simple root with $1<z_\gamma<\tfrac32$. There is a profile $F_\gamma\ge0$, positive and smooth on $(0,z_\gamma)$ and zero on $[z_\gamma,\infty)$, such that

$$f(t,R)=\bar R(t)^{-4}F_\gamma\bigl(R/\bar R(t)\bigr),\qquad\text{equivalently}\qquad F_\gamma(z)=\bar R(t)^4f\bigl(t,z\bar R(t)\bigr)\ \text{ for all }t,$$

is a solution with $\bar R(t)^3=\bar R(0)^3+\gamma\,\alpha\,t$. The factor $\bar R(t)^4$ is forced by conservation of $\int_0^\infty R^3f\,dR=\int_0^\infty z^3F_\gamma(z)\,dz$, and the largest particle has radius $z_\gamma\bar R(t)$. Near the edge of the support:

- for the classical profile $\gamma=\tfrac49$, $F_{4/9}(z)$ tends to $0$ faster than every power of $\tfrac32-z$ as $z\uparrow\tfrac32$;
- for $\gamma\in(0,\tfrac49)$, $F_\gamma(z)\sim C_\gamma\,(z_\gamma-z)^{p(\gamma)}$ as $z\uparrow z_\gamma$, with $C_\gamma>0$ and

    $$p(\gamma)=\frac{\gamma z_\gamma^2}{1-\gamma z_\gamma^2}-1\in(-1,\infty).$$

    So $F_\gamma$ vanishes at the edge for $\gamma\in(\tfrac{25}{72},\tfrac49)$, tends to a positive limit for $\gamma=\tfrac{25}{72}$ (where $z_\gamma=\tfrac65$), and has an integrable power-law singularity at the edge for $\gamma\in(0,\tfrac{25}{72})$.

Every self-similar solution with finite total volume has compact support (Niethammer–Pego, Lemma 4.1).

(2) (Niethammer–Pego.) Let the initial number distribution of particle volumes $v\propto R^3$ be a probability measure with compact support and no atom at the supremum $\bar v(0)$ of its support. For $t\ge0$ let $\bar v(t)$ be the supremum of the support at time $t$ (it increases to $\infty$), let $\phi(t,v)$ be the fraction of the initial particles that at time $t$ have volume at least $v$, let $V=\int_0^\infty\phi(t,v)\,dv$ (constant in time), and define the rescaled distribution

$$\psi(\tau,u)=\frac{\bar v(t)}{V}\,\phi\bigl(t,\bar v(t)(1-u)\bigr)\quad(0\le u\le1),\qquad\tau=\ln\frac{\bar v(t)}{\bar v(0)} ,$$

with $\psi_0=\psi(0,\cdot)$. The self-similar solutions of part (1) are the stationary profiles $\Psi_p$ of $\psi$, labelled by $p\in(0,\infty]$; the classical profile is $\Psi_\infty$, and $\Psi_0$, equal to $1$ on $(0,1]$ with $\Psi_0(0)=0$, is the limit in which all particles have the same size (without an atom at the top of the support, $\psi(\tau,0)=0$ for every $\tau$). Convergence means that $\lim_{\tau\to\infty}\psi(\tau,u)$ exists for every $u\in[0,1]$; the limit is then $\Psi_p$ for some $p\in[0,\infty]$, and the convergence is uniform on compact subsets of $(0,1]$ (Lemma 5.2).

- (a) If $\psi_0(u)\ge a\,u^q$ for all $u\in(0,1]$, for some $a>0$ and $q<\infty$, then $\psi(\tau,\cdot)$ does not converge to the classical profile $\Psi_\infty$ (Corollaries 5.3 and 5.4).
- (b) If $\psi(\tau,u)\to\Psi_p(u)$ for every $u\in[0,1]$, for some $p\in[0,\infty)$, then $\psi_0$ is regularly varying at $0$ with exponent $p$: $\lim_{x\to0^+}\psi_0(\lambda x)/(\lambda^p\psi_0(x))=1$ for every $\lambda>0$ (Theorem 5.10, with Definition 5.5).
- (c) If $a\,u^p\le\psi_0(u)\le A\,u^p$ on $(0,1]$ for some $p\in(0,\infty)$ and $0<a\le A$, but $\psi_0$ is not regularly varying at $0$ (for example $\psi_0(u)=Cu^pe^{b\sin\ln(1/u)}$ near $u=0$, with $0<|b|<p$), then $\psi(\tau,u)$ has no limit as $\tau\to\infty$ for some $u$ (Corollary 5.3 and Theorem 5.10). Initial data whose rescaled distribution has no limit are dense for the sup-norm distance between volume rankings (Section 6).

In the variables of part (2), for $0<\gamma<\tfrac49$ the profile $F_\gamma$ of part (1) corresponds to $\Psi_p$ with $p=p(\gamma)+1=\gamma z_\gamma^2/(1-\gamma z_\gamma^2)$, and the classical profile $\gamma=\tfrac49$, where this denominator is zero, corresponds to $\Psi_\infty$. For finite $p$, Niethammer–Pego's explicit formula (their equation (19)) gives $\Psi_p(u)\propto(1-x)^p$ near the tip, where $x=(1-u)^{1/3}$ is the radius divided by the largest radius.

## Context

Graduate materials chemistry and applied analysis. LSW theory predicts the cube-root coarsening law and a universal size distribution; the rigorous analysis shows that the limiting shape of the size distribution, when there is one, is decided by the initial distribution of an arbitrarily small fraction of the largest particles.

## Depends on

None.

## Proof depends on

None.

## Expansion

Rescale radii by $\bar R(t)$ and use logarithmic time $s=\ln\bar R$; characteristics satisfy $\dot z=-(\gamma z^3-3z+3)/(\gamma z^2)$ when $\bar R(t)^3$ grows at rate $\gamma\alpha$, and a self-similar profile is supported up to the first zero $z_\gamma$ of this velocity, with essential-singularity contact at the double zero $\tfrac32$ and power-law contact at a simple zero. Niethammer and Pego work with the particle rank $\phi$ as a function of volume and rescale by the maximal volume, so that the dynamics stretches the distribution near the tip of its support and normalizes the volume; they compare the solution with sub- and supersolutions $a(\tau)\Psi_p$ and use regular variation of $\psi_0$ at $0$. A good expansion adds planned pages for measure-valued solutions of the LSW equations and their well-posedness, characteristic flows with removal at $R=0$, the classification of self-similar solutions, and regularly varying functions, and then states parts (1) and (2)(a)–(c) separately.

## Sources

- I. M. Lifshitz and V. V. Slyozov, *The kinetics of precipitation from supersaturated solid solutions*, Journal of Physics and Chemistry of Solids 19 (1961), no. 1–2, 35–50, doi:10.1016/0022-3697(61)90054-3.
- C. Wagner, *Theorie der Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*, Zeitschrift für Elektrochemie, Berichte der Bunsengesellschaft für physikalische Chemie 65 (1961), no. 7–8, 581–591, doi:10.1002/bbpc.19610650704.
- B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902, doi:10.1023/a:1004546215920; arXiv:cond-mat/9808036v2. Lemma, corollary, theorem, definition and equation numbers above refer to the arXiv version.
