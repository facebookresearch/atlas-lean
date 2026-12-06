# Slab `k`

**Slab `k`** of the time-targeted policy, as a set of times: `d_k ≤ t ≤ T` and `t < times j` for
every `j ≥ k`, where `d_k = slabStart times k`. For campaign times as in `IsCampaignTimes T times`
it is `[d_k, times k)` for `k < N` (`slab_castSucc`), and it is `[d_N, T]` for `k = N`
(`slab_last`).
