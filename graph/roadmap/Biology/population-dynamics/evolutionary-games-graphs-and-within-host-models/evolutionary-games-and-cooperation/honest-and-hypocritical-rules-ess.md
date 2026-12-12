# Thresholds for honest and hypocritical rules under public and private indirect reciprocity

Let `0 < c < b`, `0 < p < 1`, `0 < q ≤ 1` and `q̄ = p + (1 - p) q`. Read `rule x y z w` as the
action rule `xyzw`, which plays `x` against a good and `y` against a bad recipient in public and
`z` and `w` in private, and stability under a social norm `n` as `IsESSUnderRareErrors b c p q n`
(evolutionary stability at all small enough positive error rates of recorded reputations). Then
there are `16` action rules and `256` second-order social norms, and:

* `DDDD` is stable under every norm;
* if `b/c < q̄/q` and `b/c < q̄/p`, then under every norm `DDDD` is the only stable rule;
* if `b/c > q̄/p`, then the hypocritical rule `CDDD` is stable under some norm;
* the honest rule `CDCD` is stable under `n` exactly when `b/c > q̄/q` and `n` assesses, in public
  and in private, by Simple Standing (cooperation good, defection good only against a bad
  recipient), Stern Judging (cooperation good only with a good recipient, defection good only
  against a bad one) or Shunning (only cooperation with a good recipient good), possibly a
  different one of the three in each situation;
* if `b/c > q̄/((1 - p) q)`, then `CCCD` is stable under some norm, and if `b/c > q̄/(p q)`, then
  `CDCC` is stable under some norm;
* if `q < 1`, then `q̄/q = 1 + p (1 - q)/q < 1/q`.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527: the counts of rules and norms, Models and Fig. 1; the thresholds and the norms of `CDCD`, Results and Fig. 2, and S1 Text, Section 3.4 (the action rules `α`, `β`, `γ` and `ϵ` with their norms) and Section 4.2, eq. (4.4) and Table H (the reduced model's thresholds, and `DDDD` alone below both `q̄/q` and `q̄/p`); `DDDD` stable under every norm, Results and S1 Text, Section 3.1; `q̄/q` below the earlier threshold `1/q`, Results. Derived here: the identity `q̄/q = 1 + p (1 - q)/q`; the rules whose good reputation is worth less than a bad one, which the source treats by swapping good and bad (S1 Text, Section 3.1); and the proofs, through `mutantPayoff_sub_mutantPayoff`, at small positive error rates, where the source takes the limit of its conditions.
