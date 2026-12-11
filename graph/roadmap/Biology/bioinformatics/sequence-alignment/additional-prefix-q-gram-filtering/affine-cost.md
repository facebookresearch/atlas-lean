# Affine gap cost of an alignment

Over a type with a Boolean equality test, the affine gap
cost of an alignment with real costs `γo` per gap opening and `γe` per gap position is
`f + gₒ γo + gₑ γe`, where `f` is the number of columns pairing two letters that the test reports
different, `gₒ` the number of gap openings and `gₑ` the number of columns pairing a letter with
a gap.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.3.
