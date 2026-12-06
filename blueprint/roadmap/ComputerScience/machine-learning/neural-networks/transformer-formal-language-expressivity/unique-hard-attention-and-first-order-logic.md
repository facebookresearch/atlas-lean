# Masked unique-hard-attention transformers characterize $\mathsf{FO}[<]$

Masked unique-hard-attention transformers without positional encodings recognize exactly the star-free regular languages, equivalently the languages definable in first-order logic with linear order $\mathsf{FO}[<]$.

Consider fixed-depth unique-hard-attention transformer encoders over a finite alphabet $\Sigma$ without positional encodings, in which each head uses a strict mask (keys $j < i$ or keys $j > i$) with leftmost or rightmost selection, a head whose visible set is empty outputs the zero vector, and acceptance is read at the last position.

1. **Full masked class (Yang, Chiang, and Angluin, Theorems 1–4).** A formal language $\mathcal{L} \subseteq \Sigma^+$ is recognized by such a transformer, with both mask directions available, if and only if $\mathcal{L}$ is definable by a sentence of first-order logic over finite linear orders $\mathsf{FO}[<]$ (equivalently, by McNaughton–Papert–Schützenberger, $\mathcal{L}$ is star-free).
2. **One-sided regime (Theorem 5).** The same characterization holds when every head uses **strict future masking** (keys $j < i$ only) with **rightmost** selection and last-position readout. Not every one-sided regime works: with only masks $j > i$, the last position never sees an earlier symbol, so it cannot even test whether the first symbol is $a$.

In particular, without positional encodings, masked unique-hard-attention transformers capture the full star-free hierarchy while remaining unable to express non-star-free regular languages such as $(aa)^+$.

## Depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Proof depends on

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Expansion

A complete expansion formalizes the two inclusions of Yang, Chiang, and Angluin (2024):

1. **Translation from masked unique-hard attention to linear temporal logic $\mathsf{LTL}$.** Without positional encodings each layer takes only finitely many activation values. Show by induction on layer depth $\ell$ that for each possible activation value $a$ at layer $\ell$ there is an $\mathsf{LTL}$ formula true exactly at the positions whose activation is $a$, for strictly masked heads with leftmost or rightmost selection and the zero output on an empty mask; the activation vector is encoded by this family of predicates, not by a single Boolean formula.
2. **Simulation of $\mathsf{LTL}$ / $\mathsf{FO}[<]$ by masked unique-hard attention.** Apply Kamp's theorem ($\mathsf{FO}[<] = \mathsf{LTL}$ on finite words) and implement the past and future temporal operators (`Since` and `Until`) by constant-depth masked unique-hard-attention layers (and reduce two-sided masking to one-sided causal masking for Theorem 5).

## Sources

- A. Yang, D. Chiang, and D. Angluin, *Masked hard-attention transformers recognize exactly the star-free languages*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Theorems 1–5. <https://doi.org/10.52202/079017-0327>
