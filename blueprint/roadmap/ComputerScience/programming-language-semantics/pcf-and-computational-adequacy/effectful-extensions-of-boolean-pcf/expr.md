# Expressions of Boolean PCF

The expressions are
$M ::= \mathbf{fail} \mid V \mid x \mid M_1\,M_2 \mid \mathbf{fix}(f, x, M) \mid
\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$ with values
$V ::= () \mid \mathbf{true} \mid \mathbf{false} \mid \lambda x.M$. Variables are de Bruijn
indices: `lam M` binds index `0` in `M`, and `fix M` is $\mathbf{fix}(f, x, M)$, the recursive
function $f$ with $f(x) = M$, binding $x$ as index `0` and $f$ as index `1` in `M`.
