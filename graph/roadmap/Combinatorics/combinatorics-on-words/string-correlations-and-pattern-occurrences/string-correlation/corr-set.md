# Suffix–prefix overlap set

The lengths `1 ≤ r ≤ min(|A|, |B|)` for which the length-`r`
suffix of `A` equals the length-`r` prefix of `B`. For `A = B ≠ []` these are the borders of `A`,
including `r = |A|`; `corrSet [] []` is empty. In the cases used here, the autocorrelation of a
nonempty word and two words neither of which is a factor of the other, they are the positions of
Odlyzko's correlation `AB` (1985, Section 3), counted by overlap length; for other pairs that
correlation also has a position for each occurrence of `B` inside `A` that ends before the last
letter of `A`.
