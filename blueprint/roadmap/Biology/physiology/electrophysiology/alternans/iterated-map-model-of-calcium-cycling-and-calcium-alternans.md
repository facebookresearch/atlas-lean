# Iterated map model of calcium cycling and calcium alternans

**Model.** A ventricular myocyte is paced with period $T > 0$ and contains $N_T$ calcium release units (CRUs), $N_T$ a
positive integer. At
beat $k$, let $n_k = N_k/N_T$ be the fraction of CRUs that fire (calcium sparks) and $l_k = L_k/N_T$ the scaled
diastolic calcium load of the sarcoplasmic reticulum (SR). The model is the two-dimensional map

$$n_{k+1} = F(n_k, l_k) = (1 - \beta n_k)\,\big[\alpha + (1 - \alpha)\,f(n_k, l_k)\big], \qquad f(n_k, l_k) = 1 - \big[1 - \alpha\gamma(1 - \beta n_k)\big]^M,$$

$$l_{k+1} = l_k - g(n_k, l_k) + h\big(\sigma, g(n_k, l_k)\big), \qquad g(n_k, l_k) = \varepsilon\,F(n_k, l_k).$$

Its ingredients are:

- $M$, the number of neighbours that can recruit a CRU, a nonnegative integer ($M = 6$ in the source).
- The primary spark probability $\alpha(l) = \alpha_0/\big(1 + e^{-(l - l_\alpha)/s_\alpha}\big)$.
- The recruitment probability $\gamma(l) = \gamma_0/\big(1 + e^{-(l - l_\gamma)/s_\gamma}\big)$, with
  $\alpha_0, \gamma_0 \in [0, 1]$ and slope parameters $s_\alpha, s_\gamma \ne 0$.
- The refractoriness $\beta(T) = 1/\big(1 + e^{(T - T_\beta)/\tau_\beta}\big)$, with $\tau_\beta > 0$.
- The spark amplitude $\varepsilon(l, T) = (l - l_{\mathrm{nadir}})\,r(T)$, with restitution $r(T) = 1 - e^{-T/\tau_r}$, $\tau_r > 0$.
- The SR uptake $h(\sigma, g) = \sigma v T + v\ln(1 + g/\kappa)$, with SERCA parameters $v$ (maximum SERCA activity) and
  $\kappa$ (the SERCA half-activation constant), taken positive by this page (the source describes them but does not
  state their sign), and background uptake $\sigma$; $h$ is defined for $1 + g/\kappa > 0$.

The restrictions $N_T \ge 1$ and $M \ge 0$ integers, $T, \tau_\beta, \tau_r > 0$, $s_\alpha, s_\gamma \ne 0$ and the
logarithm's domain are stated by this page so that every formula is defined. Here $\alpha$, $\gamma$ and $\varepsilon$ are evaluated at $l = l_k$. The SR load update is calcium conservation:
$l_{k+1} = l_k - \varepsilon n_{k+1} + u_{k+1}$, with release $\varepsilon n_{k+1}$ and uptake $u_{k+1} = h$.

**Role of $\beta$.** In the map, $\beta N_k$ is the number of CRUs that fired at beat $k$ and have not recovered by
beat $k + 1$, and $N_T - \beta N_k$ is the number of recovered CRUs. Accordingly $\beta(T)$ decreases with $T$, and
$\beta \to 0$ ("all CRUs are recovered") as $T \to \infty$. The source's verbal description calls $\beta$ "the
probability of a CRU recovering from its firing", which contradicts these counts. This page follows the equations
and the source's heading for $\beta$, "CRU refractoriness".

**Linearization.** At a fixed point $(n_{ss}, l_{ss})$, $n_{ss} = F(n_{ss}, l_{ss})$ and
$g(n_{ss}, l_{ss}) = h(\sigma, g(n_{ss}, l_{ss}))$. The Jacobian of the map has eigenvalues

$$\lambda_{1,2} = \frac{F_n' + 1 + g_l'(h_g' - 1) \pm \sqrt{\big[F_n' + 1 + g_l'(h_g' - 1)\big]^2 - 4\big[F_n' + (h_g' - 1)(F_n' g_l' - F_l' g_n')\big]}}{2},$$

where primes denote partial derivatives at the fixed point and $h_g' = \partial h/\partial g = v/(\kappa + g)$. The
fixed point is linearly stable when $|\lambda_1|, |\lambda_2| < 1$. A real eigenvalue below $-1$ gives an oscillatory
(beat-to-beat sign-alternating) linear instability, which the source identifies with the onset of alternans; it does
not by itself show that a period-two orbit exists. The
source derives from this a stability criterion and the decoupled special cases ($\beta = 0$, $r = 1$; and
$h_g' = 1$), and studies the nonlinear dynamics (alternans, higher periodicities, chaos) by numerical simulation.

The uptake function $h$ is the source's simplification of a SERCA flux integral with Hill coefficient $1$, obtained by
assuming that cytosolic calcium decays to its baseline by the end of the cycle and that the baseline is much smaller
than the peak; the source adopts it as the uptake function of the model, and so does this page.

## Depends on

## Proof depends on

## Sources

- Z. Qu, M. B. Liu and M. Nivala, "A unified theory of calcium alternans in ventricular myocytes", *Scientific
  Reports* 6 (2016), article 35625, <https://doi.org/10.1038/srep35625>; published version (publisher PDF), read from rendered
  page images of that PDF (the text layer garbles the equations): Eqs. (1)–(2) on p. 4, (7)–(18) on p. 5, (19)–(21)
  on p. 6, (22)–(29) on p. 7, and the special cases and Eq. (36) on p. 8; the description of $\beta$ on p. 3.
