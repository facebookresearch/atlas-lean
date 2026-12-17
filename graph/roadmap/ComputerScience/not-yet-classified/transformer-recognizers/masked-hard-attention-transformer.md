# Masked hard-attention transformer with an output layer

Over the alphabet $\alpha$ and of
width $d$, it consists of a word embedding $\alpha \to \mathbb{R}^d$, applied position by
position, a list of masked hard-attention transformer layers, applied in order, and the linear
output projection $x \mapsto w \cdot x$ of the last activation to a scalar.

## Sources

- A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4.
