# Safe sequence for walk covers

For `C : Set V`, `G.IsSafe s t C X` says that `X` is a
sequence of `G` (`G.IsSequence X`) and that every `C`-walk cover `P` of `G` contains a walk `w`
with `X <+ w`, that is, with `X` obtained from `w` by deleting entries (`List.Sublist`); `X` is
then a `C`-safe sequence.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
