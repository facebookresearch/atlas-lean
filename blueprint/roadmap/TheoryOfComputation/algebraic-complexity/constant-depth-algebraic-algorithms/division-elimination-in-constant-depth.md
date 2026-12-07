# Division elimination in constant depth

This page asks when division gates can be removed from polynomial-size, constant-depth arithmetic circuits with unbounded fan-in that compute polynomials over an infinite field.

Over a field $\mathbb{F}$, an arithmetic circuit has input gates labeled by variables $x_i$ or field constants and internal gates labeled by $+$, $\times$ or $\div$, and no gate divides by the identically zero function. Its size is the number of wires and its depth the length of a longest input-output path. A family of polynomials $f_n \in \mathbb{F}[x_1, \dots, x_n]$ is in $\mathrm{AC}^0_{\mathbb{F}}$ if $f_n$ is computed by circuits of unbounded fan-in (no bound on the number of incoming wires of a gate), size $n^{O(1)}$ and depth $O(1)$. A circuit is **division-free** if it has no $\div$ gates, and a polynomial of degree $n^{O(1)}$ is one whose total degree is bounded by a polynomial in $n$.

**Theorem.** Division can be eliminated in constant depth (Strassen): over an infinite field a polynomial of degree $n^{O(1)}$ in $\mathrm{AC}^0_{\mathbb{F}}$ has a division-free $\mathrm{AC}^0_{\mathbb{F}}$ circuit.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Arithmetic AC0 over a field](arithmetic-ac0-over-a-field.md)

## Proof depends on

None.

## Sources

- R. Andrews, A. Wigderson, "Constant-depth arithmetic circuits for linear algebra problems", FOCS (2024), arXiv:2404.10839 (Theorem 2.13, credited to Strassen).
