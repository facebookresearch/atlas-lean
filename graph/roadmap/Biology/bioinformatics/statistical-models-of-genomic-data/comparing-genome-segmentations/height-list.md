# Largest height in a list of coding trees

`heightList [] = 0` and
`heightList (c :: cs) = max (height c) (heightList cs)`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, "Coding tree".
