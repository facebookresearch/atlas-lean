# Quartet Score

The quartet score of a candidate species tree `s` on the first `N` families: for each family
`g i` with `i < N` and each DISCO output `t` of it, count the quartets (ordered four-tuples of
distinct species) that both `t` and `s` display, and add these counts. Outputs with fewer than
four species contribute zero.
