# State

The state obtained from a history for `A`, defined recursively by
`state A (.T f ts) = A.exec f (ts.map (state A))`. This definition
does not assume that the history is well-formed.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
