# DCJIndel Within

At most `k` operations of the DCJ-indel model (`IsDCJIndelStep`), deleting only markers of
`SA \ SB` and inserting only markers of `SB \ SA`, turn the genome `A` on the markers `SA` into
the genome `B` on the markers `SB`: a sequence of at most `k + 1` genomes from `A` to `B`, each
obtained from the previous one by one operation (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 2.1).
