# Piecewise arithmetic circuits and piecewise AC0

This page extends arithmetic circuits by select gates, so that circuits can compute functions that are not rational, such as the monic GCD. It then defines the class of families computable piecewise in $\mathrm{AC}^0_{\mathbb{F}}$.

Over a field $\mathbb{F}$, an arithmetic circuit has input gates labeled by variables $x_i$ or field constants and internal gates labeled by $+$, $\times$ or $\div$; its size is the number of wires and its depth the length of a longest input-output path. A gate has unbounded fan-in when no bound is put on its number of incoming wires, and $\operatorname{poly}(n)$ means $n^{O(1)}$.

Functions such as the monic GCD are not rational: $\gcd(x - \alpha, x - \beta)$ is $x - \alpha$ if $\alpha = \beta$ and $1$ otherwise. A **piecewise arithmetic circuit** also has gates $\mathrm{select}(y_1, \dots, y_m)$, which output the first nonzero $y_i$ (or $0$ if all vanish); its gates compute functions $\mathbb{F}^n \to \mathbb{F}$, and no division by zero may occur on any input. For example, setting $t = \alpha - \beta$ and $b = t / \mathrm{select}(t, 1)$ (where the divisor is never zero, giving $b = 1$ if $\alpha \ne \beta$ and $b = 0$ if $\alpha = \beta$), the monic GCD $\gcd(x - \alpha, x - \beta) = b + (1 - b)(x - \alpha)$ is computed coefficientwise by a constant-depth piecewise circuit. Univariate inputs and outputs are given by their coefficient vectors.

**Definition.** A family is **computable piecewise in $\mathrm{AC}^0_{\mathbb{F}}$** if it is computed by piecewise circuits of unbounded fan-in, size $\operatorname{poly}(n)$ and depth $O(1)$.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Arithmetic AC0 over a field](arithmetic-ac0-over-a-field.md)

## Proof depends on

None.

## Sources

- R. Andrews, A. Wigderson, "Constant-depth arithmetic circuits for linear algebra problems", FOCS (2024), arXiv:2404.10839 (Section 2.2, Definitions 2.3 and 2.4).
