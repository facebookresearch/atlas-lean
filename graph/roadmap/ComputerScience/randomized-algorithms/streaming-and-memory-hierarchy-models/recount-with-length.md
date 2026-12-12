# Recount With Length

Folds over `s` with the step $(\ell, z) \mapsto (\ell + 1, \dots)$ at token `v`, where $\dots$
is `z` with 1 added to the count of each record whose key is `v`: the stream length and the
candidate frequencies are counted in one traversal.
