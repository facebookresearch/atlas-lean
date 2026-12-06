# Resolvent powers and the semigroup growth bound

Under the C0 growth bound M exp(omega*t), for lambda>omega and integers m≥1, R_lambda^m
x=(1/(m−1)!) integral_0^infinity t^(m−1)exp(−lambda*t)T(t)x dt. Hence
||R_lambda^m||≤M/(lambda−omega)^m.

## Proof sketch

Iterate the Laplace resolvent using Bochner Fubini and T(s)T(t)=T(s+t). Integrating over
the positive m-simplex gives t^(m−1)/(m−1)!, and the scalar gamma integral gives the
norm bound.

## Depends on

- [The Laplace resolvent of a C0 semigroup](laplace-resolvent.md)

## Sources

- Ralph S. Phillips, On the generation of semigroups of linear operators, Pacific Journal of Mathematics 2 (1952), 343–369, DOI 10.2140/pjm.1952.2.343 — [checked edition](https://msp.org/pjm/1952/2-3/pjm-v2-n3-p09-s.pdf), §4 Laplace operational calculus, equations(35)–(36) and the resolvent formula, printed pp.359–360, 367.
