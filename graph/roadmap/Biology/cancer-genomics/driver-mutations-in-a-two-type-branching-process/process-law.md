# Law of the branching process

For mutation probabilities `p`, the law on paths
`ℝ → V → ℕ` (product σ-algebra) of the event jump–hold chain with rates `L.eventRate p` and
successors `eventSucc`, started from one wild-type cell `Pi.single wt 1`: the image of
`JumpHold.inputMeasure (EventJumpHold.jumpPMF (L.eventRate p) eventSucc _)` under
`ω ↦ (s ↦ JumpHold.path (EventJumpHold.holdRate (L.eventRate p)) (Pi.single wt 1) ω s)`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1.
