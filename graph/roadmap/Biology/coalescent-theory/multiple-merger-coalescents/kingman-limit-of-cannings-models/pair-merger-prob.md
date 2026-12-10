# Pair Merger Prob

The **pair-merger probability** `c_N = (N)_2⁻¹ ∑_i (ν_i)_2` of one generation with parent map
`f` (Koskela, Jenkins, Johansen and Spanò 2020, Section 2), where `ν_i = offspring f i` and
`(x)_2 = x (x - 1)`: the number `CanningsModel.pairCount f` of ordered pairs of distinct children
with a common parent, divided by the number `(N)_2` of ordered pairs of distinct children. When the
children are assigned to the parents uniformly given the offspring counts, it is the probability
that two given distinct children have the same parent. For `N ≤ 1`, `(N)_2 = 0` and the value is
`0`.
