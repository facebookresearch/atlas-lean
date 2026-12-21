# Masked hard attention

At position $i$, with $U_i$ the unmasked positions and $B_i$ the
positions of $U_i$ maximizing $f_S(x_i, x_j)$, the output is $f_V(x_{C(B_i)})$ for the
tie-breaking rule $C$ if $U_i \ne \emptyset$, and $0$ if $U_i = \emptyset$.

## Sources

- A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4.
