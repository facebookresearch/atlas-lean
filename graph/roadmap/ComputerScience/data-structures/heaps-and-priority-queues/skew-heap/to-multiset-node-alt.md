# To Multiset node alt

For all trees `l` and `r` and every label `a`,
`toMultiset (.node l a r) =
({a} : Multiset α) + toMultiset l + toMultiset r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.)
