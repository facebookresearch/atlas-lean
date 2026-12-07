# T

The immediate consequence operator `T_P` of a program `P` (Abiteboul, Hull and Vianu,
Section 12.3), extended to arbitrary fact sets: `T_P(K)` consists of the facts of `K` over
non-head relations of `P` together with the immediate consequences `P.conseq K` of the rules of
`P` on `K`. On well-formed instances over the schema of `P` it agrees with the textbook
operator, which is defined only there. The companion operator `Program.immConseq P I` below
keeps all of `I` instead of only its non-head part; the two agree on iterates from an input over
non-head relations (`Program.iterate_T_eq_iterate_immConseq`).
