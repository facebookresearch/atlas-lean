# Walsh Matrix

For a map $S$ from $n$-bit to $m$-bit vectors, the integer Walsh matrix has input masks $u$ as
rows and output masks $v$ as columns. Its entry $W_S(u,v)$ is the sum over all $n$-bit inputs $x$ of
$+1$ if $u\cdot x=v\cdot S(x)$ and $-1$ otherwise, with both dot products taken modulo two.
