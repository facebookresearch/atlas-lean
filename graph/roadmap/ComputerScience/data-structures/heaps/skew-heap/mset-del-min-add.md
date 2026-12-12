# Mset del Min add

For all trees `l` and `r` and every label `a`,
`toMultiset (delMin (.node l a r)) + {a} =
toMultiset (.node l a r)`. Thus root removal deletes exactly one
occurrence of the root label, including when that label is duplicated
and with no heap hypothesis.
