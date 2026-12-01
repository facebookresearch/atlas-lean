# Residual intensity of a Milne–Eddington absorption line

In the Milne–Eddington model of a pure-absorption line formed in local thermodynamic equilibrium, with a Planck function linear in continuum optical depth and a depth-independent line-to-continuum opacity ratio $\beta$, the line's residual intensity is $(a + b\mu/(1 + \beta))/(a + b\mu)$.

Let $\tau_c \ge 0$ be the continuum optical depth, $\beta_\nu \ge 0$ the ratio of line to continuum absorption coefficient at frequency $\nu$, constant with depth, so the optical depth at $\nu$ is $\tau_\nu = (1 + \beta_\nu)\tau_c$, and assume no scattering, so the source function in both line and continuum is the Planck function $B = a + b\tau_c$ with $a > 0$, $b \ge 0$. Let the intensities at $\nu$ and in the neighbouring continuum each solve the transfer equation of the Eddington–Barbier relation in their own optical depth, with the growth condition there. Then for $\mu \in (0, 1]$ the emergent intensities are

$$I_\nu(0, \mu) = a + \frac{b\mu}{1 + \beta_\nu}, \qquad I_c(0, \mu) = a + b\mu,$$

the residual intensity and residual flux are

$$r_\nu(\mu) = \frac{a + b\mu/(1 + \beta_\nu)}{a + b\mu}, \qquad R_\nu = \frac{a + \tfrac23 b/(1 + \beta_\nu)}{a + \tfrac23 b},$$

and $0 < R_\nu \le 1$. $R_\nu$ is nonincreasing in $\beta_\nu$, equals $1$ when $\beta_\nu = 0$ or $b = 0$ (no line without a temperature gradient), and tends to $a/(a + \tfrac23 b) > 0$ as $\beta_\nu \to \infty$: the core of a strong absorption line keeps a finite residual flux.

## Depends on

- [The Eddington–Barbier relation](eddington-barbier-relation.md): the transfer equation and growth condition for each intensity in its own optical depth.

## Proof depends on

- [The Eddington–Barbier relation](eddington-barbier-relation.md)

## Expansion

As a function of $\tau_\nu$ the source function is $a + (b/(1 + \beta_\nu))\tau_\nu$, still linear, so the Eddington–Barbier relation applies at $\nu$ with slope $b/(1 + \beta_\nu)$ and in the continuum with slope $b$; the residuals are the quotients of the resulting intensities and fluxes. Monotonicity in $\beta_\nu$ is that of $1/(1 + \beta_\nu)$. The source derives the residual flux with the moment equations in the Eddington approximation, which gives $\sqrt 3$ where the exact formal solution above gives the factors $\mu$ and $\tfrac23$; with line scattering the source function is no longer $B$, which is the source's other limiting case.

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf), the Milne–Eddington equation and its pure-absorption case.
- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf), the Eddington–Barbier relation and the Eddington–Milne model.
