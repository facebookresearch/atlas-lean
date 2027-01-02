# Unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$

Every formal language recognized by a fixed-depth generalized unique-hard-attention transformer (GUHAT) lies in non-uniform $\mathsf{AC}^0$; restricted UHAT is a special case.

Let $\mathcal{L} \subseteq \Sigma^+$ be any formal language recognized by a fixed-depth ($L \ge 1$) GUHAT in the sense of Hao, Angluin and Frank, with $H \ge 1$ heads per layer, arbitrary positional encodings $p_{n, i}$ (which may depend arbitrarily on $n$ and $i$), and arbitrary attention-score and position-wise functions.

Then $\mathcal{L}$ belongs to non-uniform $\mathsf{AC}^0$ (Hao, Angluin, and Frank, Theorem 1): there exists a family of constant-depth, polynomial-size Boolean circuits of unbounded fan-in $\mathsf{AND}$ and $\mathsf{OR}$ gates and unary $\mathsf{NOT}$ gates deciding membership of length-$n$ strings in $\mathcal{L}$. In particular this holds for restricted UHAT, and their Corollary 2 lists languages outside these classes.

By contrast, for **average-hard (saturated) attention** (AHAT), which distributes weight uniformly across all positions attaining the maximum attention score, Hao, Angluin and Frank's Proposition 1 compares restricted UHAT with AHAT: AHAT recognizes $\mathrm{MAJORITY} \notin \mathsf{AC}^0$, by a construction they credit to Pérez et al. (their §4.4) Merrill, Sabharwal and Smith (2022, Theorem 5) place AHAT$(\mathbb{F})$ transformers whose internal functions are **size-preserving** within non-uniform $\mathsf{TC}^0$.

## Depends on

- [Generalized transformer](../transformer-recognizers/generalized-and-unique-hard-attention/generalized-transformer.md)
- [Unique hard attention function](../transformer-recognizers/generalized-and-unique-hard-attention/unique-hard-pool.md)
- [Generalized unique hard attention transformer (GUHAT)](../transformer-recognizers/generalized-and-unique-hard-attention/is-guhat.md)
- [Restricted transformer of dimension $d$](../transformer-recognizers/generalized-and-unique-hard-attention/is-restricted.md)
- [Unique hard attention transformer (UHAT)](../transformer-recognizers/generalized-and-unique-hard-attention/is-uhat.md)
- [Acceptance by a generalized transformer](../transformer-recognizers/generalized-and-unique-hard-attention/accepts-2.md)
- [Language recognized by a generalized transformer](../transformer-recognizers/generalized-and-unique-hard-attention/language-2.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Proof depends on

- [End-marked input](../transformer-recognizers/end-marked.md)
- [Activation values of a generalized transformer](../transformer-recognizers/generalized-and-unique-hard-attention/activations-2.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Background

- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md): impossibility of Parity via random restrictions
- [Parity is not in AC0](../../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md): Furst–Saxe–Sipser lower bound placing Parity outside non-uniform AC0

## Sources

- Y. Hao, D. Angluin, and R. Frank, *Formal language recognition by hard attention transformers: perspectives from circuit complexity*, Transactions of the Association for Computational Linguistics 10 (2022), 800–810, Theorem 1, Corollary 2, and Proposition 1. <https://doi.org/10.1162/tacl_a_00490>
- W. Merrill, A. Sabharwal, and N. A. Smith, *Saturated transformers are constant-depth threshold circuits*, Transactions of the Association for Computational Linguistics 10 (2022), 843–856, Theorem 5. <https://doi.org/10.1162/tacl_a_00493>
