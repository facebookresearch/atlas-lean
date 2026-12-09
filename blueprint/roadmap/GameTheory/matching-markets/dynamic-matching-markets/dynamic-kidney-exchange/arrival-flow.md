# Arrival Flow

Pair identifiers are natural-number arrival indices, each carrying a separate agent and
her object. Arrival times are strictly increasing on every path; `arrived t ω` is finite and
contains exactly the indices whose arrival time is at most `t`, giving local finiteness.
Arrival times and pair types are measurable. Pair types are independent, their entire vector
is independent of the arrival-time vector, and `P {ω | pairType i ω = q} = p q` for every `i`
and `q`. The total arrival count is a Poisson process of rate `rate`, and the count of each
pair type `q` is a Poisson process of rate `p q * rate`.
