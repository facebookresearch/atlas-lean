# Goodwin–Griffith and Mallet-Paret–Smith cyclic feedback oscillator theorem

This node covers the cyclic negative-feedback gene oscillator results of B. C. Goodwin (1965), J. S. Griffith (1968), J. J. Tyson and H. G. Othmer (1978), S. Hastings, J. Tyson, and D. Webster (1977), and J. Mallet-Paret and H. L. Smith (1990). Consider the $m$-variable monotone cyclic feedback loop

$$
\dot{x}_1 = f_1(x_m) - \alpha_1 x_1, \qquad \dot{x}_i = f_i(x_{i-1}) - \alpha_i x_i \quad (2 \le i \le m),
$$

with feedback sign $\delta = \operatorname{sgn}\!\left(\prod_{i=1}^m f_i'\right) \in \{-1, +1\}$, and specifically the Goodwin repression loop with linear activations $f_2, \dots, f_m$ and Hill repression $f_1(x_m) = (1 + x_m^n)^{-1}$ (the classical case is $m = 3$).

1. *Griffith's local threshold* (1968) and the secant condition: the Goodwin loop has a unique positive equilibrium $x^*$, and its linear stability is governed by the loop gain $G = n\, x_m^{*n}/(1 + x_m^{*n})$, the product of the stage gains at $x^*$ divided by the product of the decay rates. For $m = 3$ with matched (equal) decay rates, the equilibrium is linearly stable if and only if $G < 8$, and it has an eigenvalue with positive real part if and only if $G > 8$, in which case a nonconstant periodic solution exists (Hastings, Tyson, and Webster, 1977). Since $G < n$, instability requires $n > 8$: this is a necessary condition only, because whether $G$ exceeds 8 depends on the other parameters through $x^*$. For $n \le 8$ (at $m = 3$) the equilibrium is linearly stable for all decay rates. This is a local statement; global absence of periodic solutions for $n \le 8$ is not claimed. For an $m$-stage loop the threshold 8 becomes the secant value $\sec^m(\pi/m)$ (Tyson and Othmer, 1978), the bound of the secant criterion.
2. *Mallet-Paret–Smith Poincaré–Bendixson theorem* (1990): For any $m$-dimensional monotone cyclic feedback system, every compact $\omega$-limit set is either a single equilibrium, a periodic orbit, or a union of equilibria and connecting orbits (ruling out chaos in arbitrary dimension $m$).

## Depends on

- [Secant criterion](../../gene-regulatory-network-dynamics/is-diagonally-stable-cyclic-matrix-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uniqueness of the positive steady state of the $m$-variable Goodwin system and its local instability criterion: with equal decay rates, instability if and only if the loop gain exceeds $\sec^m(\pi/m)$ (8 at $m = 3$) (Tyson and Othmer, 1978), using the [secant criterion](../../gene-regulatory-network-dynamics/is-diagonally-stable-cyclic-matrix-iff.md) for stability at any decay rates, and the existence of periodic solutions beyond the threshold (Hastings, Tyson, and Webster, 1977).
2. Integer-valued discrete Lyapunov functional (number of sign changes around the cyclic loop) for monotone cyclic feedback systems.
3. Proof of the Mallet-Paret–Smith Poincaré–Bendixson theorem ruling out chaos for all monotone cyclic feedback systems in $\mathbb{R}^m$.

## Sources

- J. S. Griffith, "Mathematics of cellular control processes I. Negative feedback to one gene", *Journal of Theoretical Biology* 20 (1968), 202–208.
- J. Mallet-Paret and H. L. Smith, "The Poincaré–Bendixson theorem for monotone cyclic feedback systems", *Journal of Dynamics and Differential Equations* 2 (1990), 367–421.
- B. C. Goodwin, "Oscillatory behavior in enzymatic control processes", *Advances in Enzyme Regulation* 3 (1965), 425–438.
- J. J. Tyson and H. G. Othmer, "The dynamics of feedback control circuits in biochemical pathways", *Progress in Theoretical Biology* 5 (1978), 1–62.
- S. Hastings, J. Tyson, and D. Webster, "Existence of periodic solutions for negative feedback cellular control systems", *Journal of Differential Equations* 25 (1977), 39–64.
