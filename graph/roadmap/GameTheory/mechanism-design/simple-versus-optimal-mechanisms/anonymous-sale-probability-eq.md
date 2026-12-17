# Sale probability at a common price under independent values

Let finitely many bidders
`ι` have independent values, bidder `i`'s value having probability law `μ i` on `ℝ`, so that
the profile law is the product `Measure.pi μ`. At a common price `p`, the sale event
`{v | ∃ i, p ≤ v i}` (some value at least `p`, ties accepting) has probability
`1 - ∏ i, μ i ((-∞, p))`. Each factor is a strict refusal probability `μ i (Iio p)`, not a
right-continuous CDF value `μ i ((-∞, p])`; the two differ when `μ i` has an atom at `p`.
Independence is needed: if two bidders always have the same value, uniform on `{0, 2}`, a sale
at price `1` has probability `1 / 2`, while the product formula gives `3 / 4`.
