# Linear ODEs with measurable bounded coefficients

For A∈L_infinity(0,T;M_m(R)), f∈L2(0,T;R^m) and c0∈R^m, there is an absolutely continuous c with c′∈L2 satisfying c′+A(t)c=f almost everywhere and c(0)=c0. It is unique.

## Proof sketch

Write c=g+Lc, with g(t)=c0+integral_0^t f and (Lc)(t)=−integral_0^t A(s)c(s)ds on the Banach space C([0,T];R^m). The Volterra powers obey ||L^k||≤(||A||infinity*T)^k/k!, so sum_k L^k g converges uniformly and solves the integral equation. Its right side is absolutely continuous, with derivative f−Ac in L2. For a homogeneous difference d=Ld, iterate d=L^k d and the same factorial bound gives d=0.

## Depends on

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem10.9, finite-dimensional approximation framework; §8.2 fundamental integral characterization of one-dimensional Sobolev functions.
