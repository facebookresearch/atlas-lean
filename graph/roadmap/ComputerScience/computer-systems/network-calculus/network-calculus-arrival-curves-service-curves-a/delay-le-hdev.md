# Delay le hdev

Delay bound (Le Boudec and Thiran, *Network Calculus*, online version, Theorem 1.4.2): for a cumulative input flow `R` and any output function `R'`, if `α` is an arrival curve of `R` and the system offers service curve `β`, the virtual delay at every time is at most the horizontal deviation `h α β`. Neither `IsCumulativeFlow R'` nor causality `R' ≤ R` is needed (Le Boudec and Thiran, Theorem 1.4.2, assume `R'` is a cumulative flow; this broader form is derived here).

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Theorem 1.4.2.
