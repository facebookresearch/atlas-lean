# Suffix–prefix overlap polynomial

`∑_{r ∈ corrSet A B} z^{r-1}`, evaluated at `z`. In the
cases used here, the autocorrelation of a nonempty word and two words neither of which is a factor
of the other, it is Odlyzko's correlation `AB_z` (1985, Section 3), but not for arbitrary pairs:
for `A = ab` and `B = a`, Section 3 gives `AB_2 = 2`, counting the occurrence of `B` at the start
of `A`, while `corr A B 2 = 0`.
