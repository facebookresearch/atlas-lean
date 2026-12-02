# Run-length multiplicity encoding of a multiset

Given a finite list $x$ of natural
numbers, radix-sort $x$ using binary keys padded to a common width, then replace each maximal
run of equal values by its key and length. The empty list encodes as the empty list.

`runLengthMultiplicityEncoding_eq_iff` proves that strictly increasing keys, positive counts,
and expansion to the sorted rearrangement of $x$ characterize the output uniquely.
`mem_runLengthMultiplicityEncoding_iff` identifies its keys and their multiplicities in $x$.

Source for the radix-sort step only: Donald E. Knuth, *The Art of Computer Programming,
Volume 3: Sorting and Searching*, 2nd ed., Addison-Wesley, 1998, §5.2.5, Algorithm R,
pp. 171–173. The run-packing construction and proofs are separate.
