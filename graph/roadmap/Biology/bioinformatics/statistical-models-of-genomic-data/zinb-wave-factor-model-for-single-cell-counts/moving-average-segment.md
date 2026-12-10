# Moving Average segment

For `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`, adding `a` on a finite
set of ranks `S` changes the window mean by `(k / w) * a`, where `k` counts exactly the offsets
`0 ≤ j < w` with `s + j ∈ S`.
