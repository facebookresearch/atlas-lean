# Run Rank

Rank answered from the stored run-length encoding alone: full runs of `c` before the
run containing `r` (via `headRank` over `E`), plus the partial count `r - s` inside that
run when its stored head letter is `c`, where `s` is the predecessor run start.
