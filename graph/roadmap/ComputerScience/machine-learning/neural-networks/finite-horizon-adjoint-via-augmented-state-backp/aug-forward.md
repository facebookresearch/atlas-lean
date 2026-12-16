# Forward pass through the augmented layers

Write $L_k(x, a) = (M_k(x), a + \ell_k(x))$ for
the $k$-th augmented layer. The forward map through the first $n$ layers, on an arbitrary augmented
input, is given by $F_0 = \mathrm{id}$ and $F_{k+1} = L_k \circ F_k$.
