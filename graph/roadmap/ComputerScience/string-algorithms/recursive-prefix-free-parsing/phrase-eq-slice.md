# Phrase eq slice

Every actual phrase occurrence is the slice of the doubly padded text beginning at the
sum of the preceding phrase lengths minus their overlaps. Splitting the occurrence list,
rather than the dictionary, gives the correct start even for repeated values. Together with
`starts_eq_cuts` this identifies each observed word with the interval between consecutive
trigger starts extended by the width.
