# The source's literal definitions do not give the theorem of Section 2.4

**The source's literal definitions do not give the theorem of Section 2.4** (derived). With
loose reflection (`ReflectsLoosely`, the literal reading of the source), two variation-graph
representations of `S = {AB, AAAB}` (`A = false`, `B = true`) are both loosely `2`-complete and
`2`-faithful but not loosely equivalent. The witnesses: `G₁` has a vertex `x = true` labelled `AB`
and a vertex `y = false` labelled `AA`, the edge `y → x`, and the string paths `[x]` and `[y, x]`.
`G₂` is singular: `a = false` labelled `A` and `b = true` labelled `B`, the edges
`a → a` and `a → b`, and the string paths `[a, b]` and `[a, a, a, b]`. They disagree on the common
`1`-mer `A` at the starts of the two strings.
