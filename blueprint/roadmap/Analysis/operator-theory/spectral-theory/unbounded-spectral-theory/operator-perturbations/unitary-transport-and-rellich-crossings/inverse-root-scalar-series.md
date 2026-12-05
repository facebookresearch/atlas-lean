# The scalar inverse-root series squares to the geometric series

For |z|<1, F(z)=sum_(n≥0)c_n z^n is holomorphic and satisfies (1-z)F(z)^2=1 and F(0)=1. Equivalently, the finite convolution coefficients d_n=sum_(j=0)^n c_j c_(n-j) equal 1 for every n>=0.

## Proof sketch

The coefficient bound gives locally uniform convergence of the power series and its derivative series, so F is holomorphic. For the convolution coefficients, d_0=1. The recurrence and symmetry of c_k c_(n-k) give (n+1)d_(n+1)=sum_(k=0)^n(2k+1)c_k c_(n-k)=(n+1)d_n, so every d_n=1. If F_N=sum_(j=0)^N c_j z^j, its finite square has coefficient 1 through degree N, and coefficients between 0 and 1 at higher degrees. Hence |F_N^2-sum_(j=0)^N z^j|<=|z|^(N+1)/(1-|z|). Taking limits gives F(z)^2=1/(1-z), including z=0, and thus the stated identity.

## Depends on

- [Inverse square-root binomial coefficients](inverse-root-binomial-coefficients.md)

## Proof depends on

- [The inverse-root coefficients are positive and bounded by one](inverse-root-coefficient-bounds.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), I §4.6 equation (4.39) and following numerical-series argument, printed pp. 33–34; explicit recurrence proof.
