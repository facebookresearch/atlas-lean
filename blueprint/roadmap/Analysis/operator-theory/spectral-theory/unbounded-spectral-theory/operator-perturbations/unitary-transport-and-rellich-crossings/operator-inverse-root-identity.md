# The inverse-root series has the required inverse-square identity

For ||R||<1, B(R)^2(I-R)=(I-R)B(R)^2=I. B(R) commutes with every bounded operator commuting with R.

## Proof sketch

Put rho=||R||<1 and B_N=sum_(j=0)^N c_j R^j. Finite multiplication gives B_N^2=sum_(k=0)^(2N) d_(N,k)R^k. The scalar finite convolution identity makes d_(N,k)=1 for k<=N; positivity gives 0<=d_(N,k)<=1 afterward. Therefore ||B_N^2-sum_(k=0)^N R^k||<=rho^(N+1)/(1-rho). Taking norm limits and applying Neumann inversion gives B(R)^2=(I-R)^-1. This proves both inverse-square identities. An operator commuting with R commutes with every partial polynomial and hence with B(R).

## Depends on

- [The norm-convergent inverse-root operator series](operator-inverse-root-series.md)

## Proof depends on

- [The scalar inverse-root series squares to the geometric series](inverse-root-scalar-series.md)
- [Neumann-series inversion for bounded operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), I §4.6 equations (4.39)–(4.41) and the paragraph before (4.41), printed pp. 33–34.
