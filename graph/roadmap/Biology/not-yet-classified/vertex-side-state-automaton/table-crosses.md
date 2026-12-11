# Table Crosses

For any DNA vertex-state table `t` and pairs `a,b`, the table predicts a forced crossing
from `a` to `b` if both side entries are singleton bases and the real dart reconstructed
from the base at `a` joins those two sides. Derived here from the singleton encoding of Khan
and Patro (2021), §§4.2–4.3; this predicate does not query the graph or the reads.
