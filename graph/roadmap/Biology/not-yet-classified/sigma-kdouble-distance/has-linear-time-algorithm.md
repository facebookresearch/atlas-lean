# Has Linear Time Algorithm

A fixed word-RAM program computes the optimal doubled distance in $O(n+1)$ steps on
valid inputs with $n$ families, using words of $\lfloor \log_2(4n+1) \rfloor + c$ bits and
random access to the two adjacency arrays. The output is register zero, and the program
must halt. This is not a linear-time assertion on the bit-level encoding of the decision
problem.
