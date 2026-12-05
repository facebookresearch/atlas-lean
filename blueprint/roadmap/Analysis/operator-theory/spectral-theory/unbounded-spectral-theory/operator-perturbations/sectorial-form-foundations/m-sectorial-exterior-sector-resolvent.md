# Exterior-sector resolvents of every m-sectorial operator

Let T be m-sectorial on a nonzero complex Hilbert space, with some m-accretive shift witness. If its numerical range is contained in S_(gamma,theta) for any real gamma and 0<=theta<pi/2, every lambda outside that sector belongs to rho(T), and ||(lambda-T)^-1||<=1/dist(lambda,S_(gamma,theta)). The displayed numerical-sector vertex need not be the original m-accretive shift witness.

## Proof sketch

Let gamma_w be an m-accretive shift witness and choose the real reference mu=min(gamma,gamma_w)-1. Then mu is a resolvent point by m-accretivity and lies outside the displayed numerical sector. The numerical-range inequality gives ||(lambda-T)u||>=dist(lambda,S)||u||. The exterior of this proper closed sector is connected. Its resolvent subset is relatively open by Neumann inversion and relatively closed: if lambda_n→lambda remains a positive distance from S, the uniform inverse bound and a Neumann factor at lambda_n invert lambda-T for large n. Thus the entire exterior belongs to rho(T), with the stated bound.

## Depends on

- [M-sectorial Hilbert-space operators](m-sectorial-hilbert-operator.md)

## Proof depends on

- [Neumann-series inversion for bounded operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), V Theorem 3.2, its numerical-range component argument and §3.10, printed pp. 267–268 and 280; explicit inverse-bound/connectedness proof.
