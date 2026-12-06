# Merging a set of blocks into one

For a nonempty set `K` of parts of the partition `P`,
the partition whose parts are the union `K.sup id` of the parts in `K` and the parts of `P` not in
`K`. Its properties are separate results, not part of the definition: it coarsens `P`
(`le_mergeParts`); for `2 ≤ #K`, `K.sup id` is its only part that is not a part of `P`
(`mergeParts_sdiff`) and it has `#P.parts + 1 - #K` parts (`card_mergeParts`); and every
partition that coarsens `P` and has exactly one part that is not a part of `P` is of this form
(`eq_mergeParts`).
