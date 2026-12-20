# Calibrated language models

Corollary 1 (Kalai–Vempala), finite special case: finite document set `X`
   and finite factoid set `Y`, surjective factoid map `f` with distinguished
   `bot`, and a finitely supported probability law on document distributions.
   `g(H) ≥ MFhat - Mis_b(g,p) - 3e^{-s}/δ - sqrt(6 ln(6/δ)/n)` with
   probability at least `1 - δ`, where `g` is `pushforward f (A x)`, `p` is
   `pushforward f (D i)`, `H` is `hallucinations f bot (D i)`, and the outer
   sum is the joint draw of the world `i` and the training sample `x`. The
   bound requires `0 < δ`, `δ ≤ 1`, positive `b` (`1 ≤ b`) and positive `n`
   (`1 ≤ n`), `s`-sparse facts in the sense of `IsSparse`, regular facts and
   probabilities in the sense of `IsRegular`, and the algorithm `A` may return
   any document distribution from the sample.
