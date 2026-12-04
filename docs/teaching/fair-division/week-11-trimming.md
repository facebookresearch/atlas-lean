# Week 11: Three equal pieces and trimming

**Goal.** Build the first stage of the Selfridge–Conway protocol from Robertson–Webb queries: an exact trisection by the first agent and a trim by the second. Compute strict and tied cases exactly and account for every piece of cake, trimmings included.

**Prerequisites.** Weeks 9–10, in particular `cut_spec` and the additivity of `eval`.

## The construction

Three agents, indexed as in Lean: agent `0` (the **cutter**), agent `1` (the **trimmer**), agent `2` (the **chooser**).

1. **Trisection.** Agent `0` answers `x₁ = cut₀(0, 1/3)` and `x₂ = cut₀(x₁, 1/3)`. The second query is admissible because `eval₀(x₁, 1) = 2/3 ≥ 1/3`. The pieces `X₀ = [0, x₁]`, `X₁ = (x₁, x₂]`, `X₂ = (x₂, 1]` are disjoint, cover `[0, 1]` and are each worth `1/3` to agent `0`.
2. **Naming.** Agent `1` evaluates the three pieces and names one it values most, piece `k`; ties allowed.
3. **Trim.** If piece `k` is *strictly* better for agent `1` than its runner-up value `β`, agent `1` trims it from its left end `l`: it answers `z = cut₁(l, β)` and keeps `T` = the part of piece `k` up to `z`. The **trimmings** `(z, r]`, where `r` is the right end of piece `k`, are set aside for stage 2. On a tie at the top there is no trim and the trimmings are empty.

For a strict trim the query is admissible: `0 ≤ β ≤ eval₁(l, r) ≤ eval₁(l, 1)`. And `l ≤ z ≤ r`, because `eval₁(l, r) ≥ β` and the least point attaining `β` cannot lie past a point where the running value already reached `β`.

Sources: Procaccia, Handbook of Computational Social Choice (2016), §13.3.3, pp. 315–316; Brams and Taylor, *An Envy-Free Cake Division Protocol*, American Mathematical Monthly 102 (1995), 9–18.

**Lean.** In [`SelfridgeConway.lean`](../../../MathlibExt/GameTheory/FairDivision/SelfridgeConway.lean) (namespace `MathlibExt.GameTheory.FairDivision.SelfridgeConway`): the trisection `cutterPieces` with `measureReal_cutterPieces` (each piece is worth `1/3` to the cutter) and `cutterPieces_whole`; the trimmer's values `trimmerValues`; the trim decision `Trims`; the trim point `trimCut` with `trimCut_mem` (it lies between the piece's ends); the stage-1 pieces `stagePiece`, with `stagePiece_eq_piece` (untrimmed pieces are unchanged) and `stagePiece_subset_piece`; the trimmings `scraps`, with `scraps_eq_empty` on a tie; and `isCakePartition_stage`, which says that the stage-1 pieces together with the three pieces of the trimmings partition the cake.

## What trimming guarantees

- Agent `1` now has **two pieces tied for its maximum**: the trimmed piece `T` and its former runner-up. Week 12 needs this after agent `2` chooses.
- Agent `0` values the two untrimmed pieces at exactly `1/3` and `T` at most `1/3`, because `T` lies inside piece `k`.
- `T` together with the trimmings is the original piece, so agent `0` values them together at exactly `1/3`. Week 12 calls this agent `0`'s irrevocable advantage.
- The untrimmed pieces, `T` and the trimmings partition `[0, 1]`: nothing is discarded or counted twice.

## Exercises

**11.1 (warm-up).** Agent `0` is uniform and agent `1` is `D` (height `1/2` on `(0, 1/2]`, `3/2` on `(1/2, 1]`). Compute the trisection, agent `1`'s values for the three pieces, the trim point, `T` and the trimmings, and the values of `T` and the trimmings to both agents.

**11.2 (application).** Agent `0` is uniform. (a) Agent `1` is also uniform. What happens? (b) Agent `1` has height `6/5` on `(0, 2/3]` and `3/5` on `(2/3, 1]`. Check its mass, compute its piece values, and decide whether it trims.

**11.3 (challenge).** Prove, for arbitrary Robertson–Webb valuations: (a) the trisection pieces are each worth `1/3` to agent `0`; (b) the trim point satisfies `l ≤ z ≤ r` and `eval₁(l, z) = β`; (c) after trimming, agent `1` has two pieces tied for its maximum; (d) the two untrimmed pieces, `T` and the trimmings are pairwise disjoint and cover `[0, 1]`; (e) agent `0` values `T` at most `1/3`. Then give an example where trimming to *strictly less* than the runner-up would break (c), and explain why the protocol does not trim when the two top pieces tie.

## Worked solutions

**11.1.** Uniform trisection: `x₁ = 1/3`, `x₂ = 2/3`. Agent `1`'s values: `X₀ = [0, 1/3]`: `(1/2)(1/3) = 1/6`. `X₁ = (1/3, 2/3]`: `(1/2)(1/6) + (3/2)(1/6) = 1/3`. `X₂ = (2/3, 1]`: `(3/2)(1/3) = 1/2`. The largest, `1/2`, is strictly above the runner-up `β = 1/3`, so agent `1` trims `X₂` from `l = 2/3`: `(3/2)(z − 2/3) = 1/3`, `z = 8/9`. So `T = (2/3, 8/9]` and the trimmings are `(8/9, 1]`.

| | `T` | trimmings | together |
|---|---|---|---|
| agent 0 (uniform) | 2/9 | 1/9 | 1/3 |
| agent 1 (`D`) | 1/3 | 1/6 | 1/2 |

Agent `1`'s total over `X₀, X₁, T` and the trimmings is `1/6 + 1/3 + 1/3 + 1/6 = 1`, confirming the partition. Checked by hand.

**11.2.** (a) Every piece is worth `1/3` to agent `1`: a three-way tie, no trim, empty trimmings. Stage 2 in week 12 then hands out three empty pieces. (b) Mass `(6/5)(2/3) + (3/5)(1/3) = 4/5 + 1/5 = 1`. Piece values `2/5`, `2/5`, `1/5`. The two top pieces tie at `2/5`, so there is no trim even though the pieces are unequal. Trimming either favorite below `2/5` would leave only the other favorite. Checked by hand.

**11.3.** (a) `eval₀(0, x₁) = 1/3` and `eval₀(x₁, x₂) = 1/3` by `cut_spec`; `eval₀(x₂, 1) = 1 − 2/3` by additivity and `eval₀(0, 1) = 1`. This is `measureReal_cutterPieces`. (b) On a strict trim, `cut_spec` gives `z ∈ [l, 1]` and `eval₁(l, z) = β`. Continuity and `eval₁(l, l) = 0 ≤ β ≤ eval₁(l, r)` give an attaining point in `[l, r]`, so the least attaining point is at most `r`. On a tie, `z = r` by definition and the named piece is already worth `β`; no trim query is made. Thus `l ≤ z ≤ r` in either branch (`trimCut_mem`). (c) `eval₁(T) = β` equals the runner-up's value, and every other piece is worth at most `β`. (d) The trisection pieces partition `[0, 1]`, and piece `k` splits into its part up to `z` and `(z, r]` because `l ≤ z ≤ r`; with the empty pieces of a tie this is part of `isCakePartition_stage`. (e) `T` lies inside piece `k` (`stagePiece_subset_piece`), which agent `0` values at `1/3`. With the values in 11.1 (`1/6, 1/3, 1/2`), trimming the largest piece to `1/4` leaves a unique favorite worth `1/3`. If the chooser takes it, the trimmer cannot get a favorite. This need not happen when the two other pieces tie: the point is that trimming below the runner-up no longer *guarantees* two favorites. On a tie for largest there are already at least two favorites, so no trim is needed.
