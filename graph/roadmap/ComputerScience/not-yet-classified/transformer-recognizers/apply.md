# Masked hard-attention transformer layer

The length-preserving map
$(x_1, \dots, x_n) \mapsto (y_1, \dots, y_n)$ with $c_i = \mathrm{att}(x)_i + x_i$ and
$y_i = \mathrm{ffn}(c_i) + c_i$.

## Sources

- A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", NeurIPS 2024, §4.1, Eq. (1), read in arXiv:2310.13897v4.
