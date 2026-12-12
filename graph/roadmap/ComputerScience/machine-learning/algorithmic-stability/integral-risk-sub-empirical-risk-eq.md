# Expected generalization gap as a replace-one difference

Let `ν` be a probability law
on examples, `S ~ ν^{⊗m}` an i.i.d. sample of positive size `m`, `z' ~ ν` a fresh example, `i`
a uniform coordinate and `r ~ ρ` a seed, all independent. Then the expected gap between the
true risk `risk` and the empirical risk `empiricalRisk` of the learned hypothesis `A S r`
equals the expected replaced-minus-original loss difference of `IsOnAverageReplaceOneStable`:
`L (A (Function.update S i z') r) (S i) - L (A S r) (S i)`. Both runs use the same seed and
both losses are evaluated at the original `S i`, not at the fresh example.

The two integrability hypotheses are exactly those of `IsOnAverageReplaceOneStable`: they give
finite expectations for almost every sample-and-seed fibre, so the Bochner integral in `risk`
is not being used at a nonintegrable junk value in this equality; a null set of fibres may
still take the Bochner zero value without affecting the outer integral. No joint measurability
or bounded-loss hypothesis is needed. The size `m` is positive (`NeZero m`), and `ν` and `ρ`
are probability laws; the source rate across all sizes and its monotonicity are outside this
fixed-size form.

## Sources

- Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, §13.2, Theorem 13.2, Eq. (13.6) (the proof exchanges the fresh example with the chosen coordinate and writes the empirical risk as the uniform average over sample points).
