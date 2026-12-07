# The midpoint median is homogeneous

For every finite real multiset `s` and every real
`c`, multiplying every observation by `c` multiplies the midpoint median by `c`:
`midpointMedian (s.map (c * ·)) = c * midpointMedian s`, including when `s` is empty. For
`c < 0` the order of the observations is reversed, and the two middle values swap.
