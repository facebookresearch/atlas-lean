# The Bulow–Klemperer theorem

**The Bulow–Klemperer theorem**, bounded-density model (following Bulow and Klemperer 1996
and the proof of Roughgarden 2013, Lecture 6, Theorem 4.1, which takes `n ≥ 1` and compares
with the optimal reserve auction). Let values be i.i.d. with a continuous density `f`,
positive on `[0, h]` with `h > 0` and integrating to `1` there, and let the distribution be
regular: the virtual value `t - (1 - F t) / f t` is monotone on `[0, h]`. Then for every
number `n` of bidders and every admissible mechanism `(p, x)` for `n` bidders (`IsAdmissible`:
feasible, Bayesian incentive compatible and interim individually rational with integrable
payments), the expected revenue of the no-reserve Vickrey auction with `n + 1` bidders is at
least the expected revenue of `(p, x)` with `n` bidders. The two expectations are over `n + 1`
and `n` independent draws. The theorem asserts the weak inequality between expectations; it
does not hold pointwise.
