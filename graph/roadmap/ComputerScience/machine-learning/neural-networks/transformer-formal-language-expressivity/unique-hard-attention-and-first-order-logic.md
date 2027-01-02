# Masked unique-hard-attention transformers characterize $\mathsf{FO}[<]$

Masked unique-hard-attention transformers without positional encodings recognize exactly the star-free regular languages, equivalently the languages definable in first-order logic with linear order $\mathsf{FO}[<]$.

Consider fixed-depth unique-hard-attention transformer encoders over a finite alphabet $\Sigma$ without positional encodings, in which each head uses a strict mask (keys $j < i$ or keys $j > i$) with leftmost or rightmost selection, a head whose visible set is empty outputs the zero vector, and acceptance is read at the last position.

1. **Full masked class (Yang, Chiang, and Angluin, Theorems 1–4).** A formal language $\mathcal{L} \subseteq \Sigma^+$ is recognized by such a transformer, with both mask directions available, if and only if $\mathcal{L}$ is definable by a sentence of first-order logic over finite linear orders $\mathsf{FO}[<]$ (equivalently, by McNaughton–Papert–Schützenberger, $\mathcal{L}$ is star-free).
2. **One-sided regime (Theorem 5).** The same characterization holds when every head uses **strict future masking** (keys $j < i$ only) with **rightmost** selection and last-position readout.

In particular, without positional encodings, masked unique-hard-attention transformers capture the full star-free hierarchy while remaining unable to express non-star-free regular languages such as $(aa)^+$.

## Depends on

- [Masked hard-attention transformer with an output layer](../transformer-recognizers/masked-hard-attention-transformers/masked-hard-attention-transformer.md)
- [Strict attention mask](../transformer-recognizers/masked-hard-attention-transformers/strict-mask.md)
- [Tie-breaking rule](../transformer-recognizers/tie-break.md)
- [Masked hard attention](../transformer-recognizers/masked-hard-attention-transformers/attention.md)
- [Acceptance by a masked hard-attention transformer](../transformer-recognizers/masked-hard-attention-transformers/accepts-3.md)
- [Language recognized by a masked hard-attention transformer](../transformer-recognizers/masked-hard-attention-transformers/language-3.md)

- [Masked unique hard attention function](../transformer-recognizers/generalized-and-unique-hard-attention/masked-unique-hard-pool.md)
- [Masking of unique hard attention](../transformer-recognizers/generalized-and-unique-hard-attention/pool-mask.md)

## Proof depends on

- [Masked hard-attention transformer layer](../transformer-recognizers/masked-hard-attention-transformers/apply.md)
- [Final activations](../transformer-recognizers/masked-hard-attention-transformers/output.md)
- [Boolean RASP programs on finite words](boolean-rasp-program.md)
- [Strict linear temporal logic on finite words](strict-finite-word-temporal-logic.md)

## Expansion

1. **From masked unique-hard attention to temporal logic.** Prove that at each depth the set of activation values over all nonempty words and their positions is finite when there are no positional encodings. Prove by induction on depth that each activation value has a temporal formula that holds exactly where that value occurs. In the Boolean RASP translation, account for the positionwise updates, both strict mask directions, both tie-breaking rules, and the zero vector when the visible set is empty; then translate the Boolean vectors into temporal formulas and recover acceptance at the last position.
2. **From temporal logic to masked unique-hard attention.** Supply Kamp's finite-word equivalence between $\mathsf{FO}[<]$ and temporal logic with last-position readout. Translate strict $\mathsf{Since}$ and $\mathsf{Until}$ into Boolean RASP and show how to realize each operator by a constant number of masked unique-hard-attention layers, including the positionwise Boolean operations and the final readout. For Theorem 5, supply the since-only expressiveness result at the last position and verify that the restricted translations require only strict future masks and rightmost selection. This last reduction concerns language recognition at the last position, not agreement at every position.

## Sources

- A. Yang, D. Chiang, and D. Angluin, *Masked hard-attention transformers recognize exactly the star-free languages*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Theorems 1–5. <https://doi.org/10.52202/079017-0327>
