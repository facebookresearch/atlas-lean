# Backward pass for the total cost

Let $x_0 = x$ and $x_{k+1} = M_k(x_k)$. At the terminal
state $x_n$, the reverse pass starts from the cotangent $(\nabla \ell_N(x_n), 1)$, with the gradient
taken to be $0$ if $\ell_N$ is not differentiable at $x_n$. It applies the backward steps of the
layers $n - 1, \dots, 0$ at the states $x_{n-1}, \dots, x_0$ and returns the physical component of
the result.
