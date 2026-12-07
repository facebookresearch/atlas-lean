# Perfusion-limited physiologically-based pharmacokinetic model

A perfusion-limited physiologically-based pharmacokinetic (PBPK) model represents the body as a closed circulatory network of anatomically defined organ compartments coupled by physiological blood flows, tissue volumes, and tissue-to-blood partition coefficients.

**Definition.** Consider $m \ge 1$ parallel organ compartments indexed by $i = 1, \dots, m$ perfused by a single central blood pool of volume $V_b > 0$ and concentration $C_b(t)$ (lumping pulmonary transit). Fix positive organ volumes $V_i > 0$, organ blood flows $Q_i > 0$ summing to cardiac output $Q_{\mathrm{CO}} = \sum_{i=1}^m Q_i$, tissue-to-blood partition coefficients $K_{p,i} > 0$, intrinsic organ clearances $CL_{\mathrm{int},i} \ge 0$, unbound blood fraction $f_u \in (0, 1]$, direct central-blood elimination clearance $CL_b \ge 0$, and continuous intravenous input rate $u(t) \ge 0$ into blood. Under **perfusion-limited (well-stirred) tissue equilibration**, the venous effluent leaving organ $i$ has concentration $C_i(t) / K_{p,i}$, and the linear **PBPK mass-balance ODE system** is

$$V_i\,\frac{dC_i}{dt} = Q_i\Bigl(C_b - \frac{C_i}{K_{p,i}}\Bigr) - f_u\,CL_{\mathrm{int},i}\,\frac{C_i}{K_{p,i}} \qquad (i = 1, \dots, m),$$

$$V_b\,\frac{dC_b}{dt} = u(t) + \sum_{i=1}^m Q_i\,\frac{C_i}{K_{p,i}} - Q_{\mathrm{CO}}\,C_b - CL_b\,C_b.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- K. B. Bischoff and R. G. Brown, "Drug distribution in mammals", *Chemical Engineering Progress Symposium Series* 62(66) (1966), 33–45; modern review in M. Rowland, C. Peck, and G. Tucker, "Physiologically-based pharmacokinetics in drug development and regulatory science", *Annual Review of Pharmacology and Toxicology* 51 (2011), 45–73, <https://doi.org/10.1146/annurev-pharmtox-010510-100540>.
- I. Nestorov, "Whole body pharmacokinetic models", *Clinical Pharmacokinetics* 42(10) (2003), 883–908 (perfusion-limited PBPK mass balances), <https://doi.org/10.2165/00003088-200342100-00002>.
