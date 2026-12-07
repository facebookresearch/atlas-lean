# Structural entropy of sibling coding trees

For trees placed one after another from `a`
whose parent codes `P`, `entropyList X P a [] = 0`, and `entropyList X P a (c :: cs)` is
`nodeEntropy X (bins n a (a + width c)) P + entropy X a c + entropyList X P (a + width c) cs`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq. (3).
