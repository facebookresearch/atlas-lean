# Recording the transcript in the output

For a list `pre` of `(query, answer)` pairs and an
oracle computation `c`, the computation `withLog pre c` asks the same queries as `c`, receives the
same answers, and outputs the output of `c` together with `pre` followed by the transcript of
`c`, the list of its `(query, answer)` pairs in order.
