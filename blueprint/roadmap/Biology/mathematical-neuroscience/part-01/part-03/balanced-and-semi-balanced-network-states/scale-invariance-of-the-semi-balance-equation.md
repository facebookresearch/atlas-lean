# Scale invariance of the semi-balance equation

The rectified fixed-point equation for semi-balanced rates adds the rate vector to the input, so it sums quantities with units of rate and of input current. This page asks whether the equation changes when the rate term inside and outside the positive part is multiplied by a positive constant.

**Setting.** Let $W$ be an $n \times n$ matrix (the effective connectivity of the mean-field rate model), let $X \in \mathbb R^n$ (the external input) and let $r \in \mathbb R^n$ (the population rates). Write $[\cdot]_+$ for the entrywise positive part, $[x]_+ = \max(0, x)$.

**Theorem.** Moreover, for every $c > 0$, $[Wr + X + r]_+ = r$ holds if and only if $[Wr + X + c\,r]_+ = c\,r$, so mixing quantities with units of rate and of input current is harmless.

## Depends on

None.

## Proof depends on

- [Semi-balanced states as rectified fixed points](semi-balanced-states-as-rectified-fixed-points.md)

## Expansion

In the case analysis for the fixed-point form, $r_a > 0$ forces $[Wr+X]_a = 0$, and $r_a = 0$ forces $[Wr+X]_a \le 0$. The scaling statement follows because this case analysis never uses the value of $r_a > 0$.

## Sources

- C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations in neural circuits with approximate excitatory-inhibitory balance", PLoS Computational Biology 16 (2020) e1008192, Methods, Theorem 3 (Eqs. 6–7), <https://doi.org/10.1371/journal.pcbi.1008192> (PMC7526938).
