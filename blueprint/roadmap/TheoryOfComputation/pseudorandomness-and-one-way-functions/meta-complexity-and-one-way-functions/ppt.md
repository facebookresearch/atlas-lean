# PPT

Oracle distinguishers whose output is that of one uniform polynomial-time
oracle machine, using `q(n)` independent fair bits. Both its next-query function
and final decision are polynomial-time computable, and the number of rounds is
polynomial in `n`. Its input encodes unary `n` and the random tape. Queries of
length at most `n` are padded with false to length `n`; longer queries stop the
run. Equality is required for every tape and oracle, so this is an extensional
running-time restriction, rather than merely a bound on oracle queries.
