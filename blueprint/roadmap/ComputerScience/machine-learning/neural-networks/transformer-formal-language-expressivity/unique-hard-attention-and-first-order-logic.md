# Masked unique-hard-attention transformers characterize $\mathsf{FO}[<]$

Masked unique-hard-attention transformers without positional encodings recognize exactly the star-free regular languages, equivalently the languages definable in first-order logic with linear order $\mathsf{FO}[<]$.

Consider fixed-depth unique-hard-attention transformer encoders over a finite alphabet $\Sigma$ without positional encodings, equipped with strict future and/or past causal masking (and leftmost or rightmost tie-breaking).

A formal language $\mathcal{L} \subseteq \Sigma^+$ is recognized by such a masked unique-hard-attention transformer if and only if $\mathcal{L}$ is definable by a sentence of first-order logic over finite linear orders $\mathsf{FO}[<]$ (equivalently, by McNaughton–Papert–Schützenberger, $\mathcal{L}$ is a star-free regular language; Yang, Chiang, and Angluin, Theorems 1–4 for two-sided strict masking and Theorem 5 for one-sided causal masking).

In particular, without positional encodings, masked unique-hard-attention transformers capture the full star-free hierarchy while remaining unable to express non-star-free regular languages such as $(aa)^+$.

## Depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Proof depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Expansion

A complete expansion formalizes the two inclusions of Yang, Chiang, and Angluin (2024):

1. **Translation from masked unique-hard attention to linear temporal logic $\mathsf{LTL}$.** Show by induction on layer depth $\ell$ that every strictly masked unique-hard-attention head with rightmost or leftmost tie-breaking computes an $\mathsf{LTL}$ formula (using the finite reachable activation alphabet over $\Sigma$ without positional encodings).
2. **Simulation of $\mathsf{LTL}$ / $\mathsf{FO}[<]$ by masked unique-hard attention.** Apply Kamp's theorem ($\mathsf{FO}[<] = \mathsf{LTL}$ on finite words) and implement the past and future temporal operators (`Since` and `Until`) by constant-depth masked unique-hard-attention layers (and reduce two-sided masking to one-sided causal masking for Theorem 5).

## Sources

- A. Yang, D. Chiang, and D. Angluin, *Masked hard-attention transformers recognize exactly the star-free languages*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Theorems 1–5. <https://doi.org/10.52202/079017-0327>
