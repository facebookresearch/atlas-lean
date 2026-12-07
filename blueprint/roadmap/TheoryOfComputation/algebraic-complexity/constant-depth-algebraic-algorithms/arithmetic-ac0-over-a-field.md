# Arithmetic AC0 over a field

This page defines arithmetic circuits over a field and the class arithmetic $\mathrm{AC}^0$: families of rational functions that have polynomial-size, constant-depth arithmetic circuits whose gates may have any number of inputs.

Over a field $\mathbb{F}$, write $\mathbb{F}(x)$ for the field of rational functions in the variables $x = (x_1, \dots, x_n)$. An **arithmetic circuit** is a directed acyclic graph whose input gates are labeled by variables $x_i$ or field constants and whose internal gates are labeled by $+$, $\times$ or $\div$; each gate computes a rational function in $\mathbb{F}(x)$, and no gate divides by the identically zero function. Its size is the number of wires and its depth the length of a longest input-output path. The fan-in of a gate is its number of incoming wires, and a circuit has unbounded fan-in when no bound is put on the fan-in of its gates. Here $\operatorname{poly}(n)$ means $n^{O(1)}$.

**Definition.** A family $\{f_n\}$ of rational functions (or tuples of them) is in **arithmetic $\mathrm{AC}^0$**, written $\mathrm{AC}^0_{\mathbb{F}}$, if $f_n$ is computed by circuits of unbounded fan-in, size $\operatorname{poly}(n)$ and depth $O(1)$.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

None.

## Sources

- R. Andrews, A. Wigderson, "Constant-depth arithmetic circuits for linear algebra problems", FOCS (2024), arXiv:2404.10839 (Section 2.2, Definitions 2.1 and 2.2).
