# Insert Obs Law

Independent Poisson counts of BSC parity reports: the count at start `i`, stream `j` and
reported bit `b` has mean `c n log n / (n - insertWidth q)` times `q j` times `1 - theta p`
when `b = mateParity q S i j` and `theta p` otherwise, clipped at `0`.
The start is uniform among the common valid positions and independent of separation,
whose law is `q`. The BSC crossover is the prerequisite's `theta p = 2 p (1 - p)`.
This common-start boundary convention keeps both endpoints on the chromosome.
