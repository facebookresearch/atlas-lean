# Moving Average eq sum div

Set `h = ⌊(w − 1)/2⌋`. If `0 < w`, `h ≤ t` and `t − h + w ≤ n`, `movingAverage z` at `t`
equals `(∑_{j < w} z(t − h + j)) / w`, with natural offsets starting at zero.
