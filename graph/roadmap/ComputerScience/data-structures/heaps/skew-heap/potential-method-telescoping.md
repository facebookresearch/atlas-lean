# Potential method telescoping

For every well-formed skew-heap operation history `ot`,
`cost_sum skewAmortized ot =
acost_sum skewAmortized ot - (Phi (state skewAmortized ot) : ℝ)`.
This is the rose-tree history form of the potential method's
telescoping identity; it is not a statement about arbitrary
persistent reuse of a state.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§19.1; T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
