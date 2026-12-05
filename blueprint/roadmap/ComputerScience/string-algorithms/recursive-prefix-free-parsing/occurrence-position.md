# Occurrence position

For `0 < w` and a real row `j ≤ |t|`, split the actual phrase sequence at the owner of
padded predecessor `w+j-1`. The context begins precisely `pre.length` letters into that phrase,
its length is at least `w`, and the parse suffix after the owner starts at `before.length+1`.
`before` counts phrase occurrences, not dictionary entries, even when phrases repeat.
