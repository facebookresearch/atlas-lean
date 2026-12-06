# Message Step

A materialized vector and its arithmetic work. Each inner-loop update uses one real
multiplication and one addition. Input tables are read without recomputing previous messages;
work on natural-number counters and construction of the input tables are excluded.
