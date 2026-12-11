# The forking algorithm

**The forking algorithm**, in the fresh-query specialization used here (Pointcheval and
Stern; the algorithm `F_A` of Bellare and Neven's general forking lemma). Draw coins `s`
from `X` and independent uniform tapes `t` and `t'`, and run
the forking experiment `forkWith A s t t'`: run `A` against the lazy random oracle that answers
fresh queries from `t`; if the run names a position `p` at a fresh query, rerun `A` on the same
coins with the answers of `t` before position `p` and the answers of `t'` from position `p` on;
succeed when the rerun names the same position and `t p ≠ t' p`, and then return `p` and both
outputs. The tapes are finite: a run that asks a fresh query at or beyond counter `Q` stops
with its default (`none` here), where an unrestricted lazy random oracle would answer it.
