# Abs moving Average le rms

For `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`, the same window bounds
its mean by its root mean square: `|(∑_{j < w} z(s + j)) / w| ≤ √((∑_{j < w} z(s + j)²) / w)`.
