# EWith Oracle

Deterministic exponential time with a Boolean oracle, expressed by exponential
padding: one polynomial-time oracle language agrees with the original language on
inputs encoded together with `2 ^ (c * |x|)` padding bits, for a fixed constant `c`.
The self-delimiting pair encoding is the existing canonical bitstring encoding.
Polynomial time in this padded length is `2 ^ O(|x|)` time in the original length.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 2009, Chapter 3 (padding) and Chapter 5 (oracle machines).
