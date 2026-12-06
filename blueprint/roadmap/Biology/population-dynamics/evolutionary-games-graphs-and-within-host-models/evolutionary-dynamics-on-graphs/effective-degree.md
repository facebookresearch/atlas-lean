# Simpson degree and effective degree of an isothermal graph

**Simpson degree and effective degree of an isothermal graph** (Allen, Lippner and Nowak
2019, Eqs. (1) and (3)). Let `W` be the weight matrix of a weighted graph on a finite vertex set
`V`, with `w_ij = W i j`. In the source the graph is connected and isothermal: `w_ij = w_ji ≥ 0`,
`w_ii = 0`, `∑_j w_ij = 1` for every vertex `i`, and the edges of positive weight form a connected
graph. The definitions apply to every real matrix, with Lean's conventions `0⁻¹ = 0` and
`x / 0 = 0`: a vertex whose weights all vanish has `κ_i = 0`, and `κ̃ = 0` when
`∑_i τ_i κ_i⁻¹ = 0`; neither case arises in the source's setting. The results about the
definitions state their hypotheses.

* The **Simpson degree** of a vertex `i` is `κ_i = (∑_j w_ij²)⁻¹` (`simpsonDegree`).
* The **coalescence times** `τ_ij` solve `τ_ii = 0` and `τ_ij = 1 + ½ ∑_k (w_ik τ_jk + w_jk τ_ik)`
  for `i ≠ j` (`IsCoalescenceTime`, the source's Eq. (16)). `coalescenceTime` is the solution when
  these equations have exactly one, as they have on a connected isothermal graph
  (`coalescenceTime_spec`), and `0` otherwise.
* The **remeeting time** of a vertex `i` is `τ_i = 1 + ∑_j w_ij τ_ij` (`remeetingTime`, the source's
  Eq. (18)).
* The **effective degree** is the `τ`-weighted harmonic average of the Simpson degrees,
  `κ̃ = (∑_i τ_i) / ∑_i τ_i κ_i⁻¹`.

In the source, `τ_ij` is the expected time until two random walks started at `i` and `j` meet,
where in each step one of the two walks, chosen with probability `½`, moves from its vertex `u` to
a vertex `v` with probability `w_uv`, and `τ_i` is the expected remeeting time of two such walks
started at `i`; the source computes both from the equations above, which define them here.

## Sources

- B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs", Nat. Commun. 10 (2019) 5107, Eqs. (1), (3), (16) and (18).
