# Contents of a processor after a charged multicast schedule

Start the processors with bits $s$, run a fixed list of directories, and read processor $v$ after
$(L+2)D$ ticks, where $D$ is the list length. Each round uses one dispatch tick, $L$ transit ticks,
and one local gate tick. Simultaneous delivery to every listed subscriber is the network
assumption; it does not assert this latency for a particular physical interconnect.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. The source assumes logarithmic message delivery; the exact $(L+2)D$ tick convention with dispatch and local work is defined here.
