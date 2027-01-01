# Goodwin operon model with state-dependent transcription and translation delays

**Setting.** Let $M(t)$, $I(t)$, $E(t)$ be the concentrations of mRNA, intermediate protein and effector in a cell growing exponentially at rate $\mu \ge 0$, nonnegative at all real times, and let $\gamma_X + \mu$ be the degradation rates $\gamma_X$ augmented by dilution. Let $v_M(E)>0$ be the transcription velocity and $v_I(M)>0$ the translation velocity, positive at nonnegative arguments, and let $a_M, a_I > 0$ be the lengths of the transcribed and translated regions. The delays $\tau_M(t), \tau_I(t) \ge 0$, $t \ge 0$, are [defined implicitly by the threshold conditions](has-threshold-delays.md)

$$a_M=\int_{t-\tau_M(t)}^{t}v_M\big(E(s)\big)\,ds,\qquad a_I=\int_{t-\tau_I(t)}^{t}v_I\big(M(s)\big)\,ds,$$

and the [dynamics](has-dynamics.md), as right derivatives at every $t \ge 0$, are

$$\frac{dM}{dt}=\beta_Me^{-\mu\tau_M(t)}\frac{v_M(E(t))}{v_M(E(t-\tau_M(t)))}f\big(E(t-\tau_M(t))\big)-(\gamma_M+\mu)M(t),$$

$$\frac{dI}{dt}=\beta_Ie^{-\mu\tau_I(t)}\frac{v_I(M(t))}{v_I(M(t-\tau_I(t)))}M\big(t-\tau_I(t)\big)-(\gamma_I+\mu)I(t),\qquad \frac{dE}{dt}=\beta_EI(t)-(\gamma_E+\mu)E(t).$$

Here $\beta_M$ is the maximal transcription initiation flux and $f$ is a [free-operator fraction](is-feedback.md): for $x \ge 0$, $f(x)=\frac{1+K_1x^n}{1+Kx^n}$ with $K>K_1\ge 0$ for a repressible operon, or $f(x)=\frac{1+K_1x^n}{K+K_1x^n}$ with $K>1$, $K_1 \ge 0$ for an inducible operon, with $n>1$.

**Theorem.** In this setting:

- If $0<v_M^{\min}\le v_M\le v_M^{\max}$ and $0<v_I^{\min}\le v_I\le v_I^{\max}$ at nonnegative arguments, then for every $t \ge 0$

$$\frac{a_M}{v_M^{\max}}\le\tau_M(t)\le\frac{a_M}{v_M^{\min}},\qquad \frac{a_I}{v_I^{\max}}\le\tau_I(t)\le\frac{a_I}{v_I^{\min}}.$$

- If the velocities are constant at nonnegative arguments, $v_M = c_M > 0$ and $v_I = c_I > 0$, then for every $t \ge 0$ the threshold conditions give the positive constant delays $\tau_M=a_M/c_M$ and $\tau_I=a_I/c_I$, and the velocity ratios equal $1$. If moreover $\mu=0$, so that $\gamma_X + \mu = \gamma_X$, the dynamics hold exactly when the constant-delay [Goodwin equations](has-goodwin-dynamics.md)

$$\dot M(t)=\beta_Mf\big(E(t-\tau_M)\big)-\gamma_MM(t),\qquad \dot I(t)=\beta_IM(t-\tau_I)-\gamma_II(t),\qquad \dot E(t)=\beta_EI(t)-\gamma_EE(t)$$

  hold with $\tau_M = a_M/c_M$ and $\tau_I = a_I/c_I$.
- The Goodwin equations with both delays equal to zero are the classical instantaneous model $\dot M=F(E)-\gamma_MM$, $\dot I=\beta_IM-\gamma_II$, $\dot E=\beta_EI-\gamma_EE$ with $F=\beta_Mf$.

The theorem holds for every real $\mu$, and it needs no positivity of $v_M$ and $v_I$ beyond what its first two parts assume. Gedeon et al. (2022) assume $\mu \ge 0$ and positive velocities; the more general statement without those assumptions is derived here.

## Sources

- T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang, "Operon dynamics with state dependent transcription and/or translation delays", *J. Math. Biol.* 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1, <https://doi.org/10.1007/s00285-021-01693-0>.
