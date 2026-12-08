# Economy Coordinates

Real product coordinates for `z : I × (Fin (H + 1) → U)`. The endowment block,
indexed by `.inl (h, s, l)`, is `z.1.val h s l`. The utility block, indexed by
`.inr (h, j)`, is the `j`th coordinate of `z.2 h` in the chart selected at `w h`,
namely `chartAt (EuclideanSpace ℝ (Fin d)) (w h) (z.2 h) j`.
