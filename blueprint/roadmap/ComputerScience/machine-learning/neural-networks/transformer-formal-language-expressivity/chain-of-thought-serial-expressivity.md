# Expressive power of log-precision transformers with chain of thought

Allowing $t(n)$ autoregressive chain-of-thought steps bounds fixed-depth log-precision transformers within $\mathsf{L}$ at $t(n) = O(\log n)$, recognizes all regular languages at $t(n) = \Theta(n)$, and captures $\mathsf{P}$ at polynomial $t(n)$.

For a function $t : \mathbb{N} \to \mathbb{N}$, let $\mathsf{CoT}(t(n))$ denote the class of formal languages decided by a fixed-depth, $O(\log n)$-precision causally masked decoder transformer that generates $t(n)$ intermediate tokens autoregressively on an input of length $n$ before outputting its final accept/reject token.

Under the uniform log-precision model of Merrill and Sabharwal (ICLR 2024):

1. **Space upper bound and logarithmic steps (Theorem 4).** Every language in $\mathsf{CoT}(t(n))$ is decidable in deterministic space $O(t(n) + \log n)$; in particular, $\mathsf{CoT}(O(\log n)) \subseteq \mathsf{L}$.
2. **Regular languages and polynomial-time Turing-machine simulation (Theorems 1 and 2, Corollary 2.1).** With $t(n) = \Theta(n)$ steps, $\mathsf{CoT}(\Theta(n))$ recognizes every regular language (Theorem 1). More generally, for every polynomial time bound $t(n) \le n^c$ ($c \ge 1$), $\mathsf{TIME}(t(n)) \subseteq \mathsf{CoT}(t(n))$ (Theorem 2 and Corollary 2.1).
3. **Characterization of $\mathsf{P}$.** Combining the space/time simulation bounds over polynomial $t(n)$ yields $\mathsf{CoT}(\operatorname{poly}(n)) = \mathsf{P}$.

## Depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)
- [Transformer expressivity: Turing completeness vs log-precision TC0 upper bound](../../transformers-and-language-models/transformer-expressivity-turing-completeness-vs-log-precisio.md)
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)

## Proof depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)
- [Transformer expressivity: Turing completeness vs log-precision TC0 upper bound](../../transformers-and-language-models/transformer-expressivity-turing-completeness-vs-log-precisio.md)
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)

## Expansion

A complete expansion separates the upper and lower simulation theorems:

1. **Autoregressive decoder definition with $t(n)$ steps.** Formalize the $t(n)$-step autoregressive rollout of a $c \log(n + t(n))$-bit decoder transformer with causal masking.
2. **Upper bound $\mathsf{CoT}(t(n)) \subseteq \mathsf{SPACE}(t(n) + \log n)$ (Theorem 4).** Show that storing the $t(n)$ generated tokens and recomputing each forward pass in logspace yields deterministic space $O(t(n) + \log n)$, specializing to $\mathsf{L}$ for $t(n) = O(\log n)$.
3. **Lower bound simulating polynomial-time Turing machines (Theorem 2 and Corollary 2.1).** Represent each step's tape head movement and written symbol as a chain-of-thought token, and construct a fixed-depth log-precision causal attention layer that retrieves the most recent symbol written at the current tape cell via positional arithmetic.

## Sources

- W. Merrill and A. Sabharwal, *The expressive power of transformers with chain of thought*, Twelfth International Conference on Learning Representations (ICLR 2024), Theorems 1–4 and Corollary 2.1. <https://proceedings.iclr.cc/paper_files/paper/2024/hash/1f59721c106ea80f613299039112f651-Abstract-Conference.html>
