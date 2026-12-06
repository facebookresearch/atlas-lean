# Substring Scan

For any natural `n` and supplied edge lengths `edges`, return
`(n * (n + 1) / 2 - edges.sum, edges.length)` in one fold. Subtraction truncates at zero.
The first component counts distinct nonempty substrings when `n` is the text length and `edges`
is its canonical LCP array; arbitrary inputs need not come from a text.
