# Indel call

An indel call over an alphabet `α` (any type) is a triple `(t, p, d)` of a
type `t`, insertion or deletion, a natural number `p`, its position, and a word `d : List α`, its
indel string. On a reference sequence, the position counts the letters before the indel
(`IndelCall.alt`).

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence": an indel is an insertion or a deletion of a given length that occurs at a given position in the reference sequence.
