# Restricting a matrix-multiplication circuit to a smaller size

For every field $F$ and
natural numbers $n \le N$, if an arithmetic circuit $c$ over $F$ computes the product of two
$N \times N$ matrices, then some arithmetic circuit over $F$ computes the product of two
$n \times n$ matrices and has at most as many gates as $c$. It pads the inputs with zeros and
reads the top-left $n \times n$ block of the outputs.
