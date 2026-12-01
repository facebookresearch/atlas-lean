# Suppression of Ostwald ripening by first-order reactions

The source's reduced theory in Section III treats a binary $A/B$ fluid, with $\phi^A=1-\phi^B$ and $\psi=1$.
Its free energy is the polynomial double well $f(\phi^B)=(b/2)(\phi^B)^2(1-\phi^B)^2$, not a Flory–Huggins free energy.
Droplets rich in $B$ exchange material with a background fluid of volume $V_s$. First-order reactions produce $B$
from $A$ with rate constant $k_f$ and convert it back with rate constant $k_b$. In the large-system limit, the background
fraction is $\phi_0^B=k_f/(k_f+k_b)$, the stationary solution of the source's background balance (14) without its
finite-system droplet-flux term. This does not identify the finite-system background fraction with the total average.

As explicit page domains for the displayed formulas, take $k_f,k_b,D_B,\gamma,b,V_s>0$, $\beta=2/b>0$, and positive
droplet radii. Here $D_B$ is the background diffusivity and $\gamma$ the surface tension; the source gives
$\gamma\beta=w/6$ for interface width $w$. Its Laplace-pressure approximation is $\phi_+^B\approx\gamma\beta/R$.
Droplets interact only through the mean background concentration.

**Approximate results of the effective model.** For small surface tension and droplets small compared with the
reaction–diffusion length $[D_B/(k_f+k_b)]^{1/2}$:

1. For $\phi_0^B\ll1/4$ at fixed $k_f/k_b$, the source reports the saddle-node threshold

    $$k_f^c=\frac{4D_B}{(3\gamma\beta)^2}\frac{(\phi_0^B)^4}{1-\phi_0^B}.$$

    In the reduced steady-radius equation from its growth law (13),
    $-(k_b/3)R^3+D_B\phi_0^B R-D_B\gamma\beta=0$, positive roots exist for $k_f\le k_f^c$.
    At equality the two positive roots coalesce at $R=3\gamma\beta/(2\phi_0^B)$; none exist above the threshold.
    This equality-case calculation is a consequence derived here from that reduced equation, not a claim about the
    full phase-field system.

2. For a state of $N\ge2$ equal droplets of radius $\bar R$, the $(N-1)$-fold material-exchange mode at fixed
    background fraction and total droplet volume has growth rate

    $$\lambda=\frac{D_B\gamma\beta}{\bar R^3}-\frac{2k_b}{3}.$$

    This mode decays exactly when $\lambda<0$, equivalently
    $\bar R>(3D_B\gamma\beta/(2k_b))^{1/3}$. The source identifies it as the slowest mode of its mean-field model.
    It does not exist for $N=1$; no single-droplet conclusion is drawn from it.

3. Using the high-density volume estimate $\bar V\approx k_fV_s/((k_f+k_b)N)$, the condition $\lambda<0$ is
    approximated by $\chi>1$, where

    $$\chi=\frac{V_s}{2\pi D_B\gamma\beta N}\frac{k_fk_b}{k_f+k_b}.$$

The nonreactive comparison uses only the rate formula at $k_b=0$, giving $\lambda>0$ for every positive radius;
it does not evaluate $k_f/(k_f+k_b)$ at two zero rates. These are formal effective-model predictions, with an
approximate volume estimate in item 3, not rigorous results about the underlying phase-field equations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Further decomposition would state the coarse-grained growth law (13), the coupled droplet/background dynamics of
Appendix D and their linearization. A controlled approximation of the phase-field system and an error bound for the
high-density volume estimate are separate prerequisites, not supplied by the formulas above.

## Sources

- D. Zwicker, A. A. Hyman and F. Jülicher, "Suppression of Ostwald ripening in active emulsions", *Physical Review E*
  92 (2015), 012317, <https://doi.org/10.1103/PhysRevE.92.012317>. Author-hosted published version read: Section II,
  Eqs. (1) and (6), and Section III's binary-fluid specialization, $\psi=1$, Eqs. (13)–(21) and Fig. 3(b);
  Appendix D, Eqs. (D4a)–(D4b) and the exchange-mode multiplicity. The source states that droplets do not form when
  $k_f$ exceeds (17); the equality case above follows from its reduced cubic. Typeset pages 3–6 and 12 were checked.
