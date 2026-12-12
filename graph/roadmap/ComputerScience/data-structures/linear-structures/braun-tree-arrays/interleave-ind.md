# Interleave ind

Induction principle for `List.interleave`: the recursive call swaps
the two lists, so ordinary list induction does not apply. It suffices
to prove the base case `P [] ys` for all `ys`, and the swapped-cons
case `P ys xs → P (x :: xs) ys`.
