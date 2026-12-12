# Goodwin–Griffith and Mallet-Paret–Smith cyclic feedback oscillator theorem

This node covers the cyclic negative-feedback gene oscillator theorems of B. C. Goodwin (1965), J. S. Griffith (1968), and J. Mallet-Paret and H. L. Smith (1990). Consider the $m$-variable monotone cyclic feedback loop

$$
\dot{x}_1 = f_1(x_m) - \alpha_1 x_1, \qquad \dot{x}_i = f_i(x_{i-1}) - \alpha_i x_i \quad (2 \le i \le m),
$$

with feedback sign $\delta = \operatorname{sgn}\!\left(\prod_{i=1}^m f_i'\right) \in \{-1, +1\}$, and specifically the classical 3-variable Goodwin biochemical repression loop ($m = 3$, linear activation $f_2, f_3$, Hill repression $f_1(x_3) = (1 + x_3^n)^{-1}$).

1. *Griffith's secant/Hill threshold* (1968): In the 3-variable Goodwin oscillator, no periodic solution (and no Hopf instability of the unique positive equilibrium) can occur for Hill cooperativity $n \le 8$; for $n > 8$ and matched decay rates, the unique steady state destabilizes via Hopf bifurcation into a limit cycle (more generally, for an $m$-stage equal-decay negative loop, the secant threshold is $n > \sec^m(\pi/m)$).
2. *Mallet-Paret–Smith Poincaré–Bendixson theorem* (1990): For any $m$-dimensional monotone cyclic feedback system, every compact $\omega$-limit set is either a single equilibrium, a periodic orbit, or a union of equilibria and connecting orbits (ruling out chaos in arbitrary dimension $m$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uniqueness of the positive steady state in the $m$-variable Goodwin negative-feedback system and exact Routh–Hurwitz / secant-condition instability criterion $n > \sec^m(\pi/m)$ (reducing to $n > 8$ at $m = 3$).
2. Integer-valued discrete Lyapunov functional (number of sign changes around the cyclic loop) for monotone cyclic feedback systems.
3. Proof of the Mallet-Paret–Smith Poincaré–Bendixson theorem ruling out chaos for all monotone cyclic feedback systems in $\mathbb{R}^m$.

## Sources

- J. S. Griffith, "Mathematics of cellular control processes I. Negative feedback to one gene", *Journal of Theoretical Biology* 20 (1968), 202–208.
- J. Mallet-Paret and H. L. Smith, "The Poincaré–Bendixson theorem for monotone cyclic feedback systems", *Journal of Dynamics and Differential Equations* 2 (1990), 367–421.
- B. C. Goodwin, "Oscillatory behavior in enzymatic control processes", *Advances in Enzyme Regulation* 3 (1965), 425–438.
