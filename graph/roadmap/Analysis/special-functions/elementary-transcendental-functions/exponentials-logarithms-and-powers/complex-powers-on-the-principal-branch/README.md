# Complex powers on the principal branch

For complex $z,w$ with $z\ne0$, the principal power $z^w$ is $\exp(w\log z)$, using the logarithm with imaginary part in $(-\pi,\pi]$. At zero base the value is $1$ when $w=0$ and $0$ otherwise.

## Idea

On the negative real axis the chosen argument is $\pi$, rather than $-\pi$. In particular this choice assigns $i$ rather than $-i$ to the half power of $-1$.

## Statements

- [A single-valued power for complex arguments](a-single-valued-power-for-complex-arguments.md) (`Complex.cpow`)
- [Principal power of a product when the arguments add without wrapping](principal-power-of-a-product-without-argument-wrap.md) (`Complex.mul_cpow`)
