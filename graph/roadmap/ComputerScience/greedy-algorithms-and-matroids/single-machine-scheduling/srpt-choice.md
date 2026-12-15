# Srpt Choice

One-slot greedy choice for SRPT given the strict prefix before slot `t`.

Among the jobs released by `t` (`(jobs j).release ≤ t`) that are unfinished
(`0 < remaining jobs pref j t`, computed from the prefix `pref`), runs one
with least remaining processing time, breaking ties by least `j` in the linear
order. Returns `none` (idle) when no job is released and unfinished. Selection
minimizes the remaining time over the candidate image and then takes the least
job attaining that minimum.
