# Public-coin randomized communication complexity with error `ε`

`randCommComplexity f ε`
is the least cost of a public-coin protocol (`PublicCoinProtocol`, with a nonempty finite
set of shared random strings) computing `f : {0, 1}^n × {0, 1}^n → {0, 1}` whose error
probability (`PublicCoinProtocol.errorProb`) is at most `ε` on every input pair; it is the
`R^{cc}_ε(f)` of T. Lee and A. Shraibman, "Lower bounds in communication complexity",
*Foundations and Trends in Theoretical Computer Science* 3 (2009).
