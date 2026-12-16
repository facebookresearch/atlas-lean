# Reconstruction

From row $k + 1$ and profit $p$: read the addresses of rows $k + 1$ and
$k$, read and compare $A(k + 1, p)$ and $A(k, p)$; if they differ, read $p_k$, subtract it from
$p$, set bit $k$ of the witness vector, read the value $v_k$ and add it to the running value.
