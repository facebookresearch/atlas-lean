# Total number of leaves of a list of coding trees

`leavesList [] = 0` and
`leavesList (c :: cs) = leaves c + leavesList cs`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, "Coding tree".
