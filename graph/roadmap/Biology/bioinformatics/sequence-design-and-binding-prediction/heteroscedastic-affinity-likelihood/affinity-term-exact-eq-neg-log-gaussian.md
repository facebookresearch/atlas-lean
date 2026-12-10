# Affinity Term exact eq neg log gaussian PDFReal

A measured affinity's term is its **Gaussian negative log-likelihood**: for a positive
variance `v`, `((a - m) ^ 2 / v + log (2π v)) / 2 = -log 𝒩(a; m, v)`, where `𝒩(a; m, v)` is the
density at `a` of the Gaussian law of mean `m` and variance `v`. The identity also holds at `v = 0`,
where no density exists and both sides are `0` by Lean's conventions.
