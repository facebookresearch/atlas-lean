# Minimizer

For positive `k`, collect the absolute starts of the leftmost lowest-scoring `k`-mers in all
windows of `d+1` consecutive `k`-mers. Injective scores induce a total order on `k`-mers; scores
preserving a given strict total order recover its minimizer (Shaw and Yu, Definition 5). This
definition also allows distinct `k`-mers to tie, choosing the leftmost occurrence.
