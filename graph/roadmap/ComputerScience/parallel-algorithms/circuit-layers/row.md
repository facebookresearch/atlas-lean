# Instruction directory for a synchronous bit round

Each processor indexed by $V$ is assigned a constant, negation, conjunction or disjunction.
Its fixed list of source addresses has length equal to that gate's arity, at most two. Different
processors can subscribe to the same sender. A directory is prepared before the input is loaded.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. This fixed-arity De Morgan instruction table is the representation defined here.
