# Activations of Hahn's transformer

On an input $x_1 \cdots x_{n+1}$, the layer-0
activation at position $i$ is $f(v_{x_i}, p_i)$. For layer $l + 1 \le L$, head $h$ at position
$i$ outputs $b_{i,h} = \sum_j \hat a_{i,j} y^{(l)}_j$ with the weights of the attention mode for the
scores $a_{i,j} = f^{\mathrm{att}}_{l,h}(y^{(l)}_i, y^{(l)}_j)$ over the full row, and
$y^{(l+1)}_i = f^{\mathrm{act}}(y^{(l)}_i, b_{i,1}, \dots, b_{i,H})$. Layers past $L$ change
nothing.

## Sources

- M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8 (2020), §3, Eqs. (1)–(3), read in arXiv:1906.06755v2.
