# Westerly wind bursts driven by multiplicative Ornstein–Uhlenbeck forcing

In the multiplicative wind model of Gottwald, Tziperman and Fedorov, a single fluctuating wind stress enters both equations of the recharge oscillator. Its random part has an amplitude that depends on the eastern Pacific temperature.

Use real numerical coordinates throughout. Measure time $t\ge 0$ in months. Let $T_e$ be the sea surface temperature anomaly in the eastern Pacific, measured in kelvins. Write $h_w$ and $h_e$ for thermocline displacements in metres in the west and east, respectively. The wind stress $\tau$ is a dimensionless index as in Eq. (4), not a pressure in pascals. The depth terms $a\tau$ and $d\tau$ in Eqs. (2) and (3) use the same numerical scale as $h_w$ and $h_e$, with $a>0$ and $d=1$.

Take positive real decay rates $r,\varepsilon$, coupling constants $b,\gamma>0$ and wind amplitude parameters $\nu_0,\nu_1>0$. Use the same $\gamma$ for either sign of $h_e$.

Let $W$ be a standard real Brownian motion and take real constants $c_1<0$ and $c_4>0$. Supply a continuous Ornstein–Uhlenbeck solution $\xi$, including its initial value $\xi(0)$, satisfying

$$
d\xi=c_1\xi\,dt+c_4\,dW.
$$

The **multiplicative wind-burst model** couples this process to the ocean through the wind stress $\tau$ as follows:

$$
\begin{aligned}
\tau &= bT_e + \bigl(\nu_0+\nu_1\max(0,T_e)\bigr)\xi, & h_e &= h_w+d\tau,\\
\dot T_e &= -r(T_e-\gamma h_e), & \dot h_w &= -\varepsilon(h_w+a\tau).
\end{aligned}
$$

The dots denote ordinary time derivatives for a given continuous path of $\xi$. The temperature factor multiplies the value of $\xi$, not a Brownian increment.

## Depends on

- [Real Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Pathwise solution of the Langevin equation](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-path-solution.md)

## Proof depends on

None.

## Sources

- G. A. Gottwald, E. Tziperman and A. Fedorov, [*An improved noise model for representing westerly wind bursts in the recharge oscillator model of ENSO*](https://npg.copernicus.org/articles/33/373/2026/npg-33-373-2026.pdf), *Nonlinear Processes in Geophysics* 33 (20 July 2026), 373–383, §§2.1–2.2, pp. 375–376, Eqs. (1)–(4), (7)–(10); §3, case 1, p. 376; Appendix A, Table A1, first model column, p. 381.
