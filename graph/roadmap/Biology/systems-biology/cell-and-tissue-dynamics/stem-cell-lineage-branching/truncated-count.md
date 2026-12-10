# Truncated Count

Stem descendants alive at elapsed time `t`, with generation cutoff `d`.
The pair at `(i,a)` supplies the lifetime and stem-daughter count of vertex `a` in founder
`i`'s binary-heap tree. A one-stem division continues through the left daughter; a two-stem
division continues through both daughters. Unresolved branches at cutoff zero are omitted.
