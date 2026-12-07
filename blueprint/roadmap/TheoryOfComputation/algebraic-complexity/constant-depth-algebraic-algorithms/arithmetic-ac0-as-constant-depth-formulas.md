# Arithmetic AC0 as constant-depth formulas

This page compares arithmetic $\mathrm{AC}^0$ with constant-depth arithmetic formulas, for families of polynomials of polynomial degree over an infinite field.

Over a field $\mathbb{F}$, a family of polynomials $f_n$ is in $\mathrm{AC}^0_{\mathbb{F}}$ if $f_n$ is computed by arithmetic circuits (gates $+$, $\times$, $\div$) of unbounded fan-in, size $n^{O(1)}$ (number of wires) and depth $O(1)$ (length of a longest input-output path). A circuit is **division-free** if it has no $\div$ gates. A **formula** is a circuit in which every gate feeds at most one other gate, so its graph is a tree; unfolding a circuit into a formula means copying each subcircuit once for every use of its output. Field constants on the edges means that each wire may multiply the value it carries by a field constant.

**Theorem.** Let $\mathbb{F}$ be an infinite field and consider families of polynomials of degree $n^{O(1)}$. Division-free circuits of constant depth and polynomial size can be unfolded into formulas of polynomial size, so for such polynomials $\mathrm{AC}^0_{\mathbb{F}}$ is the class of families computed by polynomial-size, constant-depth formulas with unbounded fan-in addition and multiplication gates and field constants on the edges.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Arithmetic AC0 over a field](arithmetic-ac0-over-a-field.md)

## Proof depends on

- [Division elimination in constant depth](division-elimination-in-constant-depth.md)

## Sources

- R. Andrews, A. Wigderson, "Constant-depth arithmetic circuits for linear algebra problems", FOCS (2024), arXiv:2404.10839 (Introduction).
