# Activation values of a generalized transformer

On an input $x_1 \cdots x_{n+1}$, the
initial activation at position $i$ is $f(x_i, i, n + 1)$. For layer $l + 1 \le K$, head $h$ at
position $i$ outputs the pooling of the previous activations with the scores
$a_{i,j} = f^{\mathrm{att}}_{l,h}(y^{(l)}_i, y^{(l)}_j)$, and
$y^{(l+1)}_i = f^{\mathrm{act}}_l(y^{(l)}_i, b_{i,1}, \dots, b_{i,H})$. Layers past $K$ change
nothing.

## Sources

- Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention transformers: perspectives from circuit complexity", TACL 10 (2022), §4.1, Definition 7, in the numbering of arXiv:2204.06618v1.
