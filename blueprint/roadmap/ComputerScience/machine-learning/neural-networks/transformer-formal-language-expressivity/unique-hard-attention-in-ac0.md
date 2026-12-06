# Unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$

Every formal language recognized by a fixed-depth unique-hard-attention transformer encoder with arbitrary positional encodings lies in the constant-depth circuit class non-uniform $\mathsf{AC}^0$.

Let $\mathcal{L} \subseteq \Sigma^+$ be any formal language recognized by a fixed-depth ($L \ge 1$) unique-hard-attention transformer encoder (UHAT) with $H \ge 1$ heads per layer, arbitrary real-valued positional encodings $p_{n, i}$ (which may depend arbitrarily on $n$ and $i$), and arbitrary position-wise functions.

Then $\mathcal{L}$ belongs to non-uniform $\mathsf{AC}^0$ (Hao, Angluin, and Frank, Theorem 1 and Corollary 2): there exists a family of constant-depth, polynomial-size Boolean circuits of unbounded fan-in $\mathsf{AND}$, $\mathsf{OR}$, and $\mathsf{NOT}$ gates deciding membership of length-$n$ strings in $\mathcal{L}$.

By contrast, replacing unique-hard attention with **average-hard (saturated) attention** — which distributes weight uniformly across all positions attaining the maximum attention score — strictly increases expressivity: average-hard-attention transformers recognize $\mathrm{MAJORITY} \notin \mathsf{AC}^0$ (Hao, Angluin, and Frank, Proposition 1), while floating-point saturated-attention transformers remain within non-uniform $\mathsf{TC}^0$ (Merrill, Sabharwal, and Smith, 2022, Theorem 5).

## Depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Proof depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Background

- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md): impossibility of Parity via random restrictions
- [Parity is not in AC0](../../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md): Furst–Saxe–Sipser lower bound placing Parity outside non-uniform AC0

## Sources

- Y. Hao, D. Angluin, and R. Frank, *Formal language recognition by hard attention transformers: perspectives from circuit complexity*, Transactions of the Association for Computational Linguistics 10 (2022), 800–810, Theorem 1, Corollary 2, and Proposition 1. <https://doi.org/10.1162/tacl_a_00490>
- W. Merrill, A. Sabharwal, and N. A. Smith, *Saturated transformers are constant-depth threshold circuits*, Transactions of the Association for Computational Linguistics 10 (2022), 843–856, Theorem 5. <https://doi.org/10.1162/tacl_a_00493>
