# Lpo Data

`LpoData L α` consists of a binary relation `R` on terms and a proof that `R s t`
holds exactly in the following cases. Either `t` is a variable occurring in `s` and
`t ≠ s`, or `s = f(u)` and `t = g(v)` are function applications and at least one of
these holds: (a) some `uᵢ` equals `t` or satisfies `R uᵢ t`; (b) `f` is above `g` in the
precedence and `R s vⱼ` for every `j`; (c) the heads are equal, `R s vⱼ` for every `j`,
and there is an index `k` with `uᵢ = vᵢ` for all `i < k` and `R uₖ vₖ`.
`L` is the finite signature, `α` the countably infinite variable set, and the precedence
is the strict order of a `PartialOrder` on the function symbols `Σ n, L.Functions n`.
`DecidableEq α` is needed for `Term.varFinset`.
