# Spectrum Form

First-order coefficients per unit mutation rate in equation (1). Write `a,b` for the
probabilities of no daughter coalescence before the split; `t,s` for the split times; `n,m` for
the mean coalescence ages conditional on daughter coalescence; and `x,y,z` for the expected
ancestral lengths subtending one, two and three of four exchangeable slots. All times and lengths
are in generations. Four entries are:

* `p10`: `2(1−a)n + 2a(t+x/4) + a(1−b)y/3`;
* `p20`: `(1−a)(t+x/4−n) + (2−a−b+ab)y/6 + (1−b)z/4`;
* `p11`: `2aby/3`;
* `p21`: `(1−a)by/3 + bz/2`.

For `p01`, `p02`, `p12`, respectively use `p10`, `p20`, `p21` with `(a,t,n)` and `(b,s,m)`
interchanged, holding `x,y,z` fixed. The expressions are exact polynomials; multiplying by the
common rate gives first-order terms, not finite-rate probabilities.
