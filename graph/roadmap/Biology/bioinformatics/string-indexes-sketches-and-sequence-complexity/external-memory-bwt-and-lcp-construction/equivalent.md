# Equivalent indel calls

Let `R` be a word over `α`, read as a reference sequence. Two
indel calls `x` and `y` are equivalent on `R` when both are valid on `R` (`IndelCall.IsValid`),
they have the same type, their indel strings have the same length, and they have the same
alternate sequence on `R` (`IndelCall.alt`).

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Equivalent Indels": two indels are equivalent if and only if they produce the same alternate sequence, and equivalent indels have the same type and the same length.
