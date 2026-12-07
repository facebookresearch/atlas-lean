# Counting failed samples

`LearnsUniformExamples A C ε δ` holds exactly when, for every
target `f ∈ C`, the following count, divided by `(2 ^ n) ^ m`, is at most `δ`: the number of
input samples `s : Fin m → Fin n → Bool` for which the learner, given the labelled sample
`(s j, f (s j))`, returns a hypothesis whose true error under the uniform measure is strictly
above `ε`. Each of the `(2 ^ n) ^ m` ordered samples has the same mass.
