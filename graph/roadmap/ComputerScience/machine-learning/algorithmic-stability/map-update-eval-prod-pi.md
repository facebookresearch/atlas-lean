# Replace-and-evaluate preserves the joint law

Fix a coordinate `i`. If `S ~ ν^{⊗m}`
and `z' ~ ν` are independent, then the pair `(Function.update S i z', S i)` of the replaced
sample and the original chosen example again has law `ν^{⊗m} ⊗ ν`: the replaced sample keeps
the sample law while the original `S i` is independent of it. This is the exchangeability
ingredient behind the on-average stability identity; it sits next to the first-marginal
statement `map_update_prod_pi`.

## Sources

- the exchange step in the proof of Theorem 13.2 of Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, §13.2.
