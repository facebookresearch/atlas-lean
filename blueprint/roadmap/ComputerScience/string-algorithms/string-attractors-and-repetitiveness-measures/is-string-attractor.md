# Is String Attractor

A string attractor meets an occurrence of every nonempty contiguous substring.
Positions are zero-based: `k` corresponds to position `k + 1` in the source. An occurrence
`pre ++ s ++ suf = T` occupies the half-open interval
`[pre.length, pre.length + s.length)`.
