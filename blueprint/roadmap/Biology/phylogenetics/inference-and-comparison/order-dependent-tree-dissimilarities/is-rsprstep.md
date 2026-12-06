# Is RSPRStep

`T'` is obtained from `T` by one **rooted subtree prune and regraft**: for the
pruned clade `A` (a proper nonempty cluster of both `T` and `T'`), the pruned
subtree keeps its shape (`T|A = T'|A`) and the remaining trees agree
(`T|Aᶜ = T'|Aᶜ`), compared by their clusters. With `A` a cluster of both trees
and both restrictions agreeing, `T'` is exactly `T` with the subtree `A` pruned
and regrafted onto the component containing `ρ`. Both trees have the taxa `Fin n` as their
leaves, each exactly once. This is meant to be the move of
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.IsRSPRStep` on the
`ρ`-augmented tree; no declaration here proves that they agree.
