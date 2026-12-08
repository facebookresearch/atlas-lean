# Run-length multiplicity encoding of a multiset

For a finite list $x$ of natural numbers, its *run-length multiplicity encoding* is the list of pairs obtained by sorting $x$, by radix sort on binary keys padded to a common width, and replacing each maximal run of equal values by the pair of that value and the length of the run. The empty list encodes as the empty list.

## Remarks

The encoding is the unique list of pairs $(k_1, c_1), \dots, (k_r, c_r)$ with $k_1 < k_2 < \dots < k_r$ and every $c_j \ge 1$ such that expanding each pair into $c_j$ copies of $k_j$ yields the sorted rearrangement of $x$ ([the characterization](run-length-multiplicity-encoding-eq-iff.md)): $\{k_1, \dots, k_r\}$ is the set of distinct values of $x$ and $c_j$ is the multiplicity of $k_j$ ([its keys and counts](mem-run-length-multiplicity-encoding-iff.md)). The radix sort is Knuth's Algorithm R (Section 5.2.5).

## Sources

- D. E. Knuth, "The Art of Computer Programming, Volume 3: Sorting and Searching", 2nd ed., Addison-Wesley, 1998.
