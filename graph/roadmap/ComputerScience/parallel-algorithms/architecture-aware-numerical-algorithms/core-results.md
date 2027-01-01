# Numerical algorithms adapted to machine architecture: core results

Reshaping numerical computations for a given machine: blocking for a small fast memory, arrays of simple processors with regular data flow, vector instructions and the data movement they imply.

Mathematics Subject Classification (MSC2020): 65Y10.

## Depends on

- [Cache-oblivious matrix multiplication](../../memory-hierarchy-algorithms/cache-oblivious-algorithms/cache-oblivious-matrix-multiplication.md)
- [Hong–Kung red–blue pebble game](../../memory-hierarchy-algorithms/red-blue-pebble-game-and-io-lower-bounds/hong-kung-red-blue-pebble-game.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Transfer count of the multistep blocked LU factorisation
2. Transfer lower bound for matrix factorisations with a small fast memory
3. Recursive blocked Cholesky factorisation and its transfer count
4. Communication-avoiding QR factorisation and its optimality
5. Systolic array for matrix–vector and matrix multiplication
6. Space–time mapping of uniform recurrences by linear schedules
7. Trapezoidal decomposition of stencil iterations and its cache complexity
8. Loop interchange and tiling that preserve dependences

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Memory-hierarchy algorithms](../../memory-hierarchy-algorithms/README.md)
- [Communication lower bounds](../../algebraic-and-numerical-algorithms/communication-lower-bounds/README.md)
- [Compiler optimization, dataflow bounds, and polyhedral loop analysis](../../computer-systems/compiler-optimization-and-polyhedral-analysis/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 65Y10, for the scope of the subject.
