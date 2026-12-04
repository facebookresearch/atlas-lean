# Temperature of a gray atmosphere in the Eddington approximation

Let $\tau \ge 0$ be the gray optical depth measured inward from the surface, and let $J, H, K : [0, \infty) \to \mathbb R$ (the mean intensity and its first and second angular moments) be continuously differentiable and $S : [0, \infty) \to \mathbb R$ (the source function) continuous. Suppose they satisfy the moment equations

$$\frac{dH}{d\tau} = J - S, \qquad \frac{dK}{d\tau} = H,$$

together with radiative equilibrium $J = S$, the Eddington closure $K = J/3$ on $[0, \infty)$, and the surface condition $J(0) = 2H(0)$ (the two-stream Eddington field with no incident radiation). Then $H$ is a constant $H_0$ and

$$J(\tau) = 3H_0\Big(\tau + \frac23\Big) \qquad (\tau \ge 0).$$

If moreover the atmosphere is in local thermodynamic equilibrium, $S = \sigma T^4/\pi$ with $\sigma > 0$ the Stefan–Boltzmann constant and $T > 0$, and $T_{\mathrm{eff}} > 0$ is defined by the flux $4\pi H_0 = \sigma T_{\mathrm{eff}}^4$, then

$$T(\tau)^4 = \frac34\, T_{\mathrm{eff}}^4\Big(\tau + \frac23\Big),$$

so $T(2/3) = T_{\mathrm{eff}}$ and the surface temperature is $T(0) = 2^{-1/4}\, T_{\mathrm{eff}}$.

## Remarks

In a plane-parallel gray atmosphere in local thermodynamic and radiative equilibrium, the Eddington closure and the two-stream surface condition $J(0)=2H(0)$ give $T^4 = \tfrac34 T_{\mathrm{eff}}^4(\tau + \tfrac23)$, so the temperature equals the effective temperature at optical depth $2/3$.

The two displayed equations are the moment equations of the gray transfer equation $\mu\, dI/d\tau = I - S$.

## Expansion

Radiative equilibrium makes $dH/d\tau = 0$. Then $dK/d\tau = H_0$ gives $K = H_0\tau + K(0)$, and the closure gives $J = 3H_0\tau + 3K(0)$; the surface condition fixes $3K(0) = J(0) = 2H_0$. Substitute $S = J$ and $H_0 = \sigma T_{\mathrm{eff}}^4/(4\pi)$. The two-stream field, $I = I_{\mathrm{out}}$ for $\mu > 0$ and $I = I_{\mathrm{in}}$ for $\mu < 0$, has $K = J/3$ exactly and, with $I_{\mathrm{in}} = 0$, $J = I_{\mathrm{out}}/2 = 2H$; for other angular distributions both relations are approximations, and the exact gray solution replaces $\tfrac23$ by the Hopf function $q(\tau)$.

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf), slides “Grey atmospheres” (frequency-independent opacity, the moment equations, and radiative equilibrium giving $S = B = J$ with constant $H$) and “The Eddington approximation(s)” (the closure $J = 3K$, the surface approximation $J(0) = 2H(0)$ from the two-stream field, $J = 3H\tau + 2H$, $F = 4\pi H = \sigma T_{\mathrm{eff}}^4$, and $T(\tfrac23) = T_{\mathrm{eff}}$, $T(0) = 0.841\, T_{\mathrm{eff}}$).
