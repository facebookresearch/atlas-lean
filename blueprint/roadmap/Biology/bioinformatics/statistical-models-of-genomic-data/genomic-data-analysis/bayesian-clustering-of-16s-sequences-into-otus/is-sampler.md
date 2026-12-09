# Is Sampler

Posterior-targeting birth–death sampling with proposal `Q`, acceptance probability `a`, accepted
birth/death kernel `B`, fixed-count update `G` and complete iteration `K`: `Q`, `B`, `G`, `K`
are Markov kernels; `a` is measurable with `a s t ≤ 1`;
`B s = (Q s).withDensity (a s) + (1 - ∫⁻ t, a s t ∂Q s) • dirac s`; `K = G ∘ₖ B`; `K` leaves
`augmentedPosterior` invariant; and from every sampler state with valid parameters, `K ^ n`
converges to `augmentedPosterior` in total variation.

Moreover, for every sampler state `s` with valid parameters: `Q s`-almost every `t` is valid,
has the same count or satisfies `IsBirthAt s i t` or `IsBirthAt t i s` for some `i`, and has
`0 < a s t`; `G s`-almost every `t` is valid with the same count; `K s`-almost every `t` is
valid with `IsMove s t`; every unused index `i` has `0 < Q s {t | IsBirthAt s i t}`; if `s` has
at least two clusters, `0 < Q s {t | ∃ i, IsBirthAt t i s}`; and for unused `i`, `j`,
`assignedDensity D x s j ≤ assignedDensity D x s i` implies
`Q s {t | IsBirthAt s i t} ≤ Q s {t | IsBirthAt s j t}`.
