# The product count applies to four specified bigram totals and a specified last bit

The proposed off-diagonal counts must equal those on the alternating switch list of
the prescribed total length. Its last bit with the start as default must also match.
Failure of either test gives no words. Diagonal counts then contribute the two
independent run-allocation factors, including when a bit never appears.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1, §1.5, positions and substrings, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies indexed substrings. The endpoint-sensitive count is local. Proved here.
