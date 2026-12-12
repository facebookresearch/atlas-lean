# Backward pass through the augmented layers

Backward pass through the first $n$ augmented
layers for input $x$, starting from an output cotangent: apply the backward steps of layers
$n-1, \dots, 0$ in turn, the step of layer $k$ at the forward activation $x_k$, where $x_0 = x$ and
$x_{k+1} = M_k(x_k)$; for $n = 0$ the cotangent is returned unchanged.
