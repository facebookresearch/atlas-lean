# One sweep step

At the coordinate `x`, delete from `st.tree` the segments `i` with
`(S i).stop + 1 = x`, insert the segments `i` with `(S i).start = x`, and add the numbers of
deleted and inserted segments to `st.deletes` and `st.inserts`. If moreover `walk` is true and
the list `byKeyDesc S L.card L` of the new tree `L` is nonempty, run `markWalk` on that list from
`st.marked`, with `top` the score of its first segment, and add its visits to `st.visits`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Algorithm 1, <https://doi.org/10.1093/bioinformatics/bty597>.
