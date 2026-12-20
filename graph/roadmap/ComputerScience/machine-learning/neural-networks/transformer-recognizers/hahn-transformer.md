# Hahn's transformer

A transformer with $L$ layers, $H$ heads per layer, embedding
dimension $k$ and activation dimension $m$ over the alphabet $\alpha$ with an end-of-sequence
symbol consists of an input embedding $v$ of the symbols, positional embeddings
$p_1, p_2, \ldots$ independent of the input, a map $f$ combining them into the layer-0
activations $y^{(0)}_i = f(v_{x_i}, p_i)$ (for example addition or concatenation), attention score
functions $f^{\mathrm{att}}_{k,h}$, a map $f^{\mathrm{act}}$ computing $y^{(k)}_i$ from
$y^{(k-1)}_i$ and the head outputs, and a readout of acceptance from the last activation.

## Sources

- M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8 (2020), §3, Eqs. (1)–(3), read in arXiv:1906.06755v2. The source implements $f^{\mathrm{act}}$ by a feedforward network with a skip connection; its hard-attention results assume nothing about these maps, and they are arbitrary here. As in Eq. (3), one map $f^{\mathrm{act}}$ serves every layer.
