# The Eddington–Barbier relation

For a semi-infinite plane-parallel atmosphere whose source function is linear in optical depth, the emergent intensity in direction $\mu$ equals the source function at optical depth $\mu$, and the emergent flux equals $\pi$ times the source function at optical depth $2/3$.

Let $\mu \in (0, 1]$, let $S : [0, \infty) \to \mathbb R$ be continuous with $|S(t)| \le C(1 + t)$ for some $C$, and let $I : [0, \infty) \to \mathbb R$ be differentiable with

$$\mu\, \frac{dI}{dt}(t) = I(t) - S(t) \quad (t \ge 0), \qquad e^{-t/\mu} I(t) \to 0 \quad (t \to \infty),$$

where $t$ is the optical depth measured inward. Then the emergent intensity is

$$I(0) = \int_0^\infty S(t)\, e^{-t/\mu}\, \frac{dt}{\mu} .$$

If $S(t) = a + bt$, then $I(0) = a + b\mu = S(\mu)$, for every $\mu \in (0, 1]$. Writing $I(0, \mu)$ for this value, the emergent flux is

$$F = 2\pi\int_0^1 I(0, \mu)\, \mu\, d\mu = \pi\Big(a + \frac{2b}{3}\Big) = \pi\, S\Big(\frac23\Big),$$

and, when $a + b \ne 0$, the limb-darkening law is $I(0, \mu)/I(0, 1) = (a + b\mu)/(a + b)$.

## Depends on

None.

## Proof depends on

- [Explicit solution of the nonscattering transfer equation](../../../EarthScience/atmosphere-and-climate/radiative-transfer-without-scattering/explicit-form.md)

## Expansion

Extend $S$ continuously to $t < 0$. The equation is $I' = -\kappa I + j$ with constant $\kappa = -1/\mu$ and $j = -S/\mu$, so the explicit solution gives, for every $L \ge 0$, $e^{-L/\mu} I(L) = I(0) - \int_0^L S(s) e^{-s/\mu}\, ds/\mu$. Let $L \to \infty$: the left side tends to $0$ and the integral converges absolutely by the linear bound on $S$. For linear $S$, $\int_0^\infty (a + bt) e^{-t/\mu}\, dt/\mu = a + b\mu$, and $2\pi\int_0^1 (a + b\mu)\mu\, d\mu = \pi(a + 2b/3)$. For nonlinear $S$ the relation is an approximation, exact to first order in the Taylor expansion of $S$ about $\tau = \mu$.

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf), slide “Emergent intensity from atmosphere”: the intensity form $I(\tau = 0, \mu) = S(\tau = \mu)$, derived for the source function $3H(\tau + \tfrac23)$ of a gray atmosphere in the Eddington approximation, which is linear in $\tau$; the lecture calls the relation approximate for other source functions.
- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf), the flux form $F = \pi S(\tau = \tfrac23)$ and the Eddington–Milne model. The limb-darkening quotient is the intensity form divided by its value at $\mu = 1$; neither lecture writes it in this form.
