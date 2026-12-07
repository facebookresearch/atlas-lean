# Entropy objective

For arrays of lengths $r+1$ and $r$, $\Phi(a,b)$ is the sum
of $h_S$ on $a$ minus its sum on $b$, where $h_S(u)=(1+u)\log_2(1+u)-u\log_2(u)$.
An empty sum is zero and the logarithmic product at zero is zero. On negative arguments
Lean's real logarithm uses the absolute value.
