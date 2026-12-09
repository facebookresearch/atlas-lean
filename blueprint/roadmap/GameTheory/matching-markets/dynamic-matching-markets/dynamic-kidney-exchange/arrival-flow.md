# Arrival Flow

An arrival flow, for a measure `P` on the outcomes, pair-type probabilities `p` and an arrival
rate `rate`, indexes pairs by natural numbers in order of arrival, each pair carrying a separate
agent and her object. On every outcome the arrival times are strictly increasing, and for each time
the finite set `arrived` holds exactly the indices whose arrival time is at most that time. Arrival
times and pair types are measurable. Pair types are independent, the whole sequence of pair types is
independent of the whole sequence of arrival times, and for every index `i` and pair type `q` the
outcomes where pair `i` has type `q` have measure $p(q)$. Under `P` the number of arrivals by each
time is a Poisson process of rate `rate`, and for each pair type `q` the number of arrivals of type
`q` is a Poisson process of rate $p(q) \cdot \mathrm{rate}$.
