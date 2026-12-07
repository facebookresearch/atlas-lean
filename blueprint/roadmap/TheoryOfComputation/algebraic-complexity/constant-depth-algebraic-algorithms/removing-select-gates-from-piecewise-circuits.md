# Removing select gates from piecewise circuits

This page asks whether select gates give piecewise arithmetic circuits more power than ordinary arithmetic circuits when the function computed is rational, with size, depth and fan-in as the measures.

Over a field $\mathbb{F}$, write $\mathbb{F}(x)$ for the field of rational functions in $x = (x_1, \dots, x_n)$. An ordinary arithmetic circuit has input gates labeled by variables $x_i$ or field constants and internal gates labeled by $+$, $\times$ or $\div$; each gate computes a rational function in $\mathbb{F}(x)$, and no gate divides by the identically zero function. A **piecewise arithmetic circuit** also has gates $\mathrm{select}(y_1, \dots, y_m)$, which output the first nonzero $y_i$ (or $0$ if all vanish); its gates compute functions $\mathbb{F}^n \to \mathbb{F}$, and no division by zero may occur on any input. For both kinds, the size is the number of wires, the depth is the length of a longest input-output path, and the fan-in is the largest number of incoming wires of a gate.

**Lemma.** Let $\mathbb{F}$ be any field and let $f \in \mathbb{F}(x)$. A piecewise circuit computing a rational function $f$ can be replaced by an ordinary circuit of the same size, depth and fan-in, that is, an arithmetic circuit without select gates that computes $f$.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Piecewise arithmetic circuits and piecewise AC0](piecewise-arithmetic-circuits-and-piecewise-ac0.md)

## Proof depends on

None.

## Sources

- R. Andrews, A. Wigderson, "Constant-depth arithmetic circuits for linear algebra problems", FOCS (2024), arXiv:2404.10839 (Lemma 2.5).
