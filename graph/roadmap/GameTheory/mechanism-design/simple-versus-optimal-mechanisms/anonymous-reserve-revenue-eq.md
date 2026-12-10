# Layer-cake formula for the reserve revenue

**Layer-cake formula for the reserve revenue**, the inclusive-tail form of Lemma 7 of
Jin–Lu–Tang–Xiao (due to Cesa-Bianchi, Gentile and Mansour). With at least one bidder, for every
reserve `r ≥ 0`, as an identity in `ℝ≥0∞`,
`AR(r) = ofReal r * P(r ≤ highestBid) + ∫⁻ t in Ioi r, P(t < secondHighestBid)`. The paper
prints the first term as `p (1 - D₁(p)) = p P(highest > p)`; the two differ when the highest
value has an atom at the reserve (one bidder of value `1` with reserve `1` earns `1`, where the
printed form gives `0`), and the inclusive form here follows the paper's proof.
