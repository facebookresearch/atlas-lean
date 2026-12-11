# The PrEP spillover equations (derived in Section 2 of the source)

Let `P` have no
disease-induced death (`P.delta j = 0` for every `j`) and let `k` be a group. Let `U₀` be an open
set of state-and-fraction pairs containing `(x₀, P.prep k)`, let `J` be an open order-connected
set of times containing `0`, and let `θ` map `J ×ˢ U₀` into `nonemptyGroups`, with
`θ (0, z) = z` and `t ↦ θ (t, z)` an integral curve of `augField P k` on `J` for every `z ∈ U₀`.
Write `ϑ t = sensitivity θ x₀ (P.prep k) t` and `X t = (θ (t, (x₀, P.prep k))).1`. Then
`ϑ 0 = 0`; for every `t ∈ J`, `e ↦ (θ (t, (x₀, e))).1` has derivative `ϑ t` at `P.prep k`;
for every `t ∈ J` and group `j`, `ϑ t (Sum.inr j) + ϑ t (Sum.inl j) = 0`; and for every
`t ∈ J`, `ϑ` has derivative `spilloverRHS P k (X t) (ϑ t)` at `t`.
