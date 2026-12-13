# Second derivatives of normalized Herglotz integrals

For a Borel probability measure $\mu$ on the unit circle, let

$$
 C(z)=\int\frac{\zeta+z}{\zeta-z}\,d\mu(\zeta),\qquad |z|<1.
$$

Fix $0<r<1$ and prescribe $C(r)=c$, $C'(r)=d$, with $\operatorname{Re}c>0$. To describe every possible $C''(r)$ put $s=(c-1)/(c+1)$, $b=2d/(c+1)^2$ and $a=s/r$. There is no such integral if $|a|>1$. If $|a|=1$, it exists exactly when $b=a$; the only function is $C(z)=(1+az)/(1-az)$, so $C''(r)=4a^2/(1-s)^3$.

In the remaining case $|a|<1$, put $A=1-|a|^2$, $R=1-r^2$, and $v=R(b-a)/(rA)$. The data are feasible exactly when $|v|\le1$. For feasible data the set of second derivatives is the full **closed** disk parametrized by

$$
 C''(r)=\frac{4b^2}{(1-s)^3}+\frac{4A}{R^2(1-s)^2}\left(v-r\bar a v^2+r(1-|v|^2)\tau\right),\qquad |\tau|\le1.
$$

In particular its radius is $4rA(1-|v|^2)/(R^2|1-s|^2)$. If $|v|<1$, every boundary point is attained by a unique normalized function $C$ (not just approached). If $|v|=1$, the disk collapses to a point and $c,d$ determine $C$ on the whole disk.

## Depends on

- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md): the kernel is integrated against the probability measure itself, not necessarily an arclength density. It equals one at $z=0$ and has real part $(1-|z|^2)/|\zeta-z|^2>0$. Uniform bounds on compact subdisks permit differentiation there, so $C$ is holomorphic with $C(0)=1$.
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): use the unrotated disk change $\phi_p(z)=(z-p)/(1-\bar p z)$, including $\phi_0(z)=z$. Its inverse is $\psi_p(w)=(p+w)/(1+\bar p w)$. Both are disk automorphisms for $|p|<1$: the difference $|1-\bar p z|^2-|z-p|^2=(1-|p|^2)(1-|z|^2)$ proves the mapping property, and substitution proves inversion.

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md): every holomorphic function $C$ on the disk with positive real part and $C(0)=1$ really is admitted by the measure formulation. For $0<t<1$ use the circle measures of densities $\operatorname{Re}C(t\zeta)$ against normalized arclength. They have mass one by the Taylor expansion of $C$ at zero. Their Herglotz integrals equal $C(tz)$: expand the kernel as $1+2\sum_{k\ge1}z^k\bar\zeta^k$, and integrate the absolutely converging Taylor series for the density at fixed $t$. The coefficient of $z^k$ is the $k$th coefficient of $C$ times $t^k$. These probability measures are tight on the compact circle, so a subnet as $t\uparrow1$ converges weakly to a probability measure. The kernel at each interior point is continuous and bounded in $\zeta$; passing to that limit gives the asserted integral.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md): the change $f=(C-1)/(C+1)$ is a bijection between the normalized positive-real functions and holomorphic disk maps with $f(0)=0$, with inverse $C=(1+f)/(1-f)$. At $r$ the prescribed values become $f(r)=s$, $f^\prime(r)=b$. Schwarz’s lemma gives $f(z)=zg(z)$ for a holomorphic $g$ with $|g|\le1$ (use the derivative at zero to remove the singularity). Then $g(r)=a$, $g^\prime(r)=(b-a)/r$. This proves impossibility when $|a|>1$; when $|a|=1$ the maximum modulus principle forces $g\equiv a$, giving exactly the stated case.
- [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md): for $|a|<1$ normalize the two disk coordinates by $w=\phi_r(z)$ and $H(w)=\phi_a(g(\psi_r(w)))$. The map $g$ takes its values in the open disk, since $g(r)$ is interior and an interior maximum of modulus one would force constancy. Now $H(0)=0$, $H^\prime(0)=R g^\prime(r)/A=v$. Write $H(w)=w k(w)$, so $|k|\le1$ and $k(0)=v$. This requires $|v|\le1$. With $\beta=k^\prime(0)$, Schwarz–Pick yields $|\beta|\le1-|v|^2$ if $|v|<1$, and $k$ is constant if $|v|=1$.
- [Schwarz–Pick lemma](schwarz-pick.md): for $|v|<1$ set $k(w)=\psi_v(\tau w)$ for any $|\tau|\le1$. This gives $k^\prime(0)=(1-|v|^2)\tau$ and hence realizes every allowed $\beta$. For $|v|=1$ take $k\equiv v$. Reversing the changes gives $g(z)=\psi_a(\phi_r(z)k(\phi_r(z)))$ and $f(z)=zg(z)$, so even the extremal choices give genuine disk maps, the prescribed first data and admissible $C$. To compute the second derivative write $z=r+u$. Then $w=u/R+ru^2/R^2+O(u^3)$, $H(w)=vw+\beta w^2+O(w^3)$ and $\psi_a(H)=a+A(H-\bar a H^2)+O(H^3)$. Multiplying by $r+u$ gives $f^{\prime\prime}(r)=2A(v-r\bar a v^2+r\beta)/R^2$. Twice differentiating $C=(1+f)/(1-f)$ gives $C^{\prime\prime}(r)=4b^2/(1-s)^3+2f^{\prime\prime}(r)/(1-s)^2$, proving the formula.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): in the nondegenerate case the disk parameter is determined by $C^{\prime\prime}(r)$. For a boundary value, $|\tau|=1$. The holomorphic quotient $\phi_v(k(w))/w$, extended at zero, is bounded by one by Schwarz’s lemma and its value at zero is exactly $\tau$. It must be identically $\tau$. This forces the explicit $k$ just constructed and hence the entire normalized map. In the collapsed case $|v|=1$, $k(0)=v$ already forces $k\equiv v$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93) and proof, printed pp. 120–121, for the representation of positive-real disk functions and the total mass and imaginary constant fixed by their value at zero. The admissibility criteria, the full second-derivative disk, and its boundary and degenerate extremizers are deductions here.
