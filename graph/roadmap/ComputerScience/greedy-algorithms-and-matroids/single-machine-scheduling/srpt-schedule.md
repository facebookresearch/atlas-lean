# Srpt Schedule

The shortest-remaining-processing-time (SRPT) schedule for `jobs`.

At each slot `t`, among the jobs released by `t` and unfinished before `t`,
runs one with least remaining processing time, breaking ties by least `j`;
idles when no job is released and unfinished. Defined slot by slot from the
prefixes in `srptPrefix`, so slot `t` runs `srptChoice` on the strict prefix
before `t`. It is a total function `Nat → Option J` defined for every slot, but it is a
specification rather than an efficient computation: evaluating a later slot recomputes
all earlier prefixes from scratch, so the cost grows faster than any polynomial in `t`.
