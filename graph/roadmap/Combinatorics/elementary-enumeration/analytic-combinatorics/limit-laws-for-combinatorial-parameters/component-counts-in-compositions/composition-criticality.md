# Criticality of a composition schema

Let $g$ and $h$ be power series with nonnegative real coefficients and positive radii of convergence $\rho_g,\rho_h\in(0,\infty]$, and suppose $h(0)=0$. Put

$$\tau_h=\lim_{x\uparrow\rho_h}h(x)\in[0,\infty],$$

the limit taken along the nonnegative real axis, with $x\to+\infty$ when $\rho_h=\infty$. The composition schema $F(z,u)=g(u\,h(z))$ is

- **subcritical** if $\tau_h<\rho_g$;
- **critical** if $\tau_h=\rho_g$;
- **supercritical** if $\tau_h>\rho_g$.

The comparisons are in $[0,\infty]$; in particular $\tau_h=\rho_g=\infty$ is the critical case.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: §IX.3, composition schema, Eq. (14) and Definition IX.2, p. 629; §VI.9, the three cases of a functional composition, pp. 411–412.
