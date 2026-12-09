# Row expression for the content sum

`rowContentSum μ = ½ ∑_{r < μ.colLen 0}
  μ.rowLen r · (μ.rowLen r − 2r − 1)`, computed in `ℂ` with zero-based rows.
All casts and subtraction in this formula are in `ℂ`.
