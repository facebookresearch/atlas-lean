# Receptor-dependent within-host reproduction number with a CTL response

**Model.** Uninfected epithelial cells $T$, infected cells $I$, free virus $V$, surface receptor (ACE2) concentration $E$ and virus-specific CTLs $C$ satisfy

$$\begin{aligned}
T' &= \lambda_1 - \beta E V T - d_T T, &
I' &= \beta E V T - d_I I - p I C, &
V' &= m d_I I - d_V V, \\
E' &= \lambda_2 - \theta\beta E V T - d_E E, &
C' &= \alpha I C \Big(1 - \frac{C}{C_{\max}}\Big) - d_c C, & &
\end{aligned}$$

with positive parameters: infection needs a receptor, so the incidence is $\beta E V T$; each entry destroys receptor at relative rate $\theta$; an infected cell releases on average $m$ virions; CTLs kill infected cells at rate $p$ and proliferate logistically up to $C_{\max}$ in response to antigen.

**Proposition.** Let $T_0 = \lambda_1/d_T$, $E_0 = \lambda_2/d_E$ and $x_0 = (T_0, 0, 0, E_0, 0)$. Let $A$ be the $(I,V)$ block of the Jacobian at $x_0$ and $F$ the new-infection matrix in those coordinates, with only nonzero entry $F_{I,V} = \beta E_0 T_0$. The [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) is

$$R_0 = \rho\big(F(F-A)^{-1}\big) = \frac{m \beta \lambda_1 \lambda_2}{d_T d_E d_V} = \frac{m\beta T_0 E_0}{d_V}.$$

1. The infection-free state $x_0$ is an equilibrium. If $R_0 < 1$, all eigenvalues of $A$ have negative real part and $x_0$ is locally asymptotically stable in $\mathbb R^5$: it is Lyapunov stable, and every sufficiently close initial state admits a forward solution, with every such solution tending to $x_0$. If $R_0 > 1$, $A$ has an eigenvalue with positive real part and $x_0$ is Lyapunov unstable.
2. A CTL-free infected equilibrium $(\bar T, \bar I, \bar V, \bar E, 0)$ with $\bar T, \bar I, \bar V, \bar E > 0$ exists if and only if $R_0 > 1$. Its receptor level is the positive root of $d_E \bar E^2 - (\lambda_2 - \theta\lambda_1)\bar E - \theta d_T d_V/(\beta m) = 0$, namely

    $$\bar E = \frac{(\lambda_2 - \theta\lambda_1) + \sqrt{(\lambda_2 - \theta\lambda_1)^2 + 4 d_E \theta d_T d_V/(\beta m)}}{2 d_E},$$

    and $\bar T = d_V/(\beta m \bar E)$, $\bar I = (\lambda_1 - d_T \bar T)/d_I$, $\bar V = m d_I \bar I / d_V$.
3. At this equilibrium the Jacobian $J$ has eigenvalue $r = \alpha \bar I - d_c$, with $(Jv)_C = r v_C$ for every perturbation $v$. A CTL response can invade in the linearization ($r > 0$) exactly when $\bar I > d_c/\alpha$.

## Informally uses

- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Remarks

The source's claims beyond the statement above. Chatterjee and Al Basir (Section 3, equilibria (4)–(9) and Theorems 2–3) (not read; unverified) also describe a coexistence equilibrium with $I^*$ a positive root of a cubic, feasible only when $I^* > d_c/\alpha$, and give Routh–Hurwitz conditions for the stability of both infected equilibria.

## Sources

- A. N. Chatterjee, F. Al Basir, "A model for SARS-CoV-2 infection with treatment", *Computational and Mathematical Methods in Medicine* 2020 (2020) 1352982, model (2), Section 3 (equilibria (4)–(9), $R_0$ in Eq. (14), Theorem 1, Theorems 2–3). The closed form for $\bar E$, the equivalence with $R_0 > 1$ and the CTL invasion eigenvalue are derived here; the source's printed expression for $\bar E$ contains sign errors. <https://doi.org/10.1155/2020/1352982> (PMC7463400).
