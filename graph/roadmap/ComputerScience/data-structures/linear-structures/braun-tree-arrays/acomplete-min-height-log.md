# Lemma 4.8

**Lemma 4.8** (Chapter 4): for an almost-complete tree, the minimal
height is `⌊log₂ (|t| + 1)⌋`. If the tree is perfect (`mh = h`) then
`|t| + 1 = 2 ^ h`, so the logarithm is `h`; otherwise `mh = h - 1` and
`2 ^ (h - 1) < |t| + 1 < 2 ^ h`, so the logarithm is `h - 1` (the strict
upper bound excludes perfection via `perfect_complete`).
