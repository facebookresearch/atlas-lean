# Total width of a list of coding trees

`widthList [] = 0` and
`widthList (c :: cs) = width c + widthList cs`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, "Coding tree".
