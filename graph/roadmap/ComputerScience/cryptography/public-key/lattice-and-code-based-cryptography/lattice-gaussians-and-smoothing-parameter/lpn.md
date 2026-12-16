# LPN

The data specifying learning parity with noise, with arithmetic in `ZMod 2`. The noise law
`noise` gives `1` probability `τ` and `0` probability `1 - τ`. For a fixed secret
`s ∈ (ZMod 2)ⁿ`, `samples n s` is the law of `(A, A s + e)`, where `A` is a uniform
`m n × n` binary matrix and `e` has `m n` independent entries drawn from `noise`. The search
experiment `searchGame n F` is `lweSearchGame noise F`: it draws `A`, a uniform secret and
uniform coins in `S n`, gives the solver `F` the samples and the coins, and tests whether it
returns the secret. The decision advantage `decisionAdvantage n D` is `lweAdvantage noise D`,
the absolute difference between the probabilities that the distinguisher `D` outputs `1` on
`(A, A s + e)` with a uniform secret `s` and on a uniform pair `(A, u)`. The decision
assumption `decisionAssumption` is `DecisionLWE` with modulus `2`, noise law `noise` in every
dimension and the admissible distinguisher families `Admissible`. In the error-secret variant,
`errorSecretSamples n` is the law of `(s, (A, A s + e))` when each coordinate of `s` is drawn
independently from `noise` and the samples are then drawn as in `samples n s`.
