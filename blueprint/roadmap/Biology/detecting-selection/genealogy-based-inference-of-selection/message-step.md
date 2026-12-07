# Message Step

One message-passing step with its arithmetic work. From a vector `v` with work count `c`, it
gives the vector whose entry `y` is `∑ x, v x * w x y` forward, or `∑ x, v x * w y x` backward, and
the work count `c + 2 d²`: each inner-loop update counts one real multiplication and one addition.
Input tables are read without recomputing previous messages; work on natural-number counters and
construction of the input tables are excluded.
