# Complete trees are universal

For `0 < n`, the complete tree of height
`h` in which every internal node has exactly `n` children has height `h`, is
`(n, h)`-universal, and has size `n ^ h`. The positivity hypothesis `0 < n`
follows the sources, where `n` counts vertices of a parity game; without it the
height claim fails (for `n = 0` and `h ≥ 1`, `completeTree 0 h = .node []` has no
children, hence no height `h`).

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of arXiv:2305.10546v2, 2025), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5 and Definition 2.2; W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside separating automata: quasi-polynomial lower bounds for parity games", *Proceedings of the 30th ACM-SIAM SODA*, 2019, arXiv:1807.10546v2, Section 2.
