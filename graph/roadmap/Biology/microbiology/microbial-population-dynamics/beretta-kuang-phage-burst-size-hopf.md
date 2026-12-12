# Beretta-Kuang marine bacteriophage model and burst-size Hopf bifurcation

In a marine bacteria–phage infection model, a positive equilibrium appears when the burst size exceeds a threshold, is stable just beyond it, and loses stability through a Hopf bifurcation as the burst size grows.

Let susceptible bacteria $S$, infected bacteria $I$ and phage $P$ satisfy $S' = \alpha S\bigl(1 - (S + I)/C\bigr) - KSP$, $I' = KSP - \lambda I$, $P' = -KSP - \mu P + b\lambda I$, with $\alpha, C, K, \lambda, \mu > 0$ and burst size $b > 1$.

**Theorem (Beretta and Kuang, 1998).** A positive equilibrium exists if and only if $b > b^* = 1 + \mu/(KC)$, with $S^* = \mu/\bigl(K(b - 1)\bigr)$. It is locally asymptotically stable for $b \in (b^*, b^* + \delta)$ for some $\delta > 0$, and there is $b_H > b^*$ at which a pair of eigenvalues crosses the imaginary axis transversally, so a Hopf bifurcation produces periodic solutions:

$$
b^* = 1 + \frac{\mu}{KC}, \qquad S^* = \frac{\mu}{K(b - 1)}.
$$

For $b \le b^*$ the phage cannot persist and solutions approach the phage-free state $(C, 0, 0)$. With a latent-period delay the authors further show stability switches as the delay varies.

## Depends on

None.

## Proof depends on

- [Local Hopf bifurcation theorem](../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Routh–Hurwitz criterion for 2×2 matrices](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The marine bacteriophage infection model and its equilibria.
2. Threshold in the burst size for existence of the positive equilibrium and phage persistence.
3. Characteristic polynomial, Routh–Hurwitz conditions and the Hopf bifurcation in b.

## Sources

- [E. Beretta and Y. Kuang, *Modeling and analysis of a marine bacteriophage infection*, Math. Biosci. 149 (1998), 57-76](https://doi.org/10.1016/S0025-5564%2897%2910015-3)
