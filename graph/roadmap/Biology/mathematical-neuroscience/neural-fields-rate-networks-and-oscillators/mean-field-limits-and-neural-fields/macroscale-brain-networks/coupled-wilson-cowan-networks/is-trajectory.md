# Is Trajectory

`IsTrajectory N F x` holds when the curve `x : ℝ → RegionalState N` solves `x' = F x` at every
real time: for every `t : ℝ` and every region `k`, the excitatory coordinate `s ↦ (x s).1 k` has
derivative `(F (x t)).1 k` at `t`, and the inhibitory coordinate `s ↦ (x s).2 k` has derivative
`(F (x t)).2 k` at `t`.
