# Masked hard-attention transformer layer

**Masked hard-attention transformer layer** of width $d$. It consists of a bilinear score
function $f_S(x, x') = x^\top S x'$, a strict mask, a tie-breaking rule, a linear value function
$f_V(x) = V x$, and a two-layer feedforward network $x \mapsto W_2 \max(W_1 x + b_1, 0) + b_2$
with ReLU activations in between.

## Sources

- A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4.
