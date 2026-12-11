# Candidate Slots

For a finite text over a linearly ordered alphabet, the candidate `(start, length)` pairs
come from each actual suffix-array row. Use one plus its LCP with either neighbor (zero at an
outer boundary); discard lengths extending past the text rather than truncating the prefix.
Both sides of one row can give the same pair. Different rows have different starts, but can spell
the same tail and yield the same decoded word when the same letter is prepended.
