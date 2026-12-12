# T insert

The natural-number recursive-equation count assigned to insertion,
with the singleton first:
`T_insert a t = T_merge (.node .leaf a .leaf) t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, Appendix B.10.)
