# Strassen algorithm

- [Strassen's matrix accumulator](strassen-matrix-accumulate.md)
- [Correctness of Strassen's matrix accumulator](strassen-matrix-accumulate-ret.md)
- [Entries of Strassen's matrix accumulator](strassen-matrix-accumulate-apply.md)
- [Operation counts of Strassen's matrix accumulator](strassen-matrix-accumulate-time.md)
- [Bound on the scalar operations of Strassen's accumulator](strassen-ops-le.md)
- [Strassen's straight-line program](strassen-program.md)
- [Steps of Strassen's program](length-strassen-program.md)
- [Multiplications of Strassen's program](mul-count-strassen-program.md)
- [Additions of Strassen's program](add-sub-count-strassen-program.md)
- [Strassen's program multiplies $2 \times 2$ matrices](run-strassen-program.md)
- [Ticks of Strassen's program](time-run-strassen-program.md)
- [Size of Strassen's circuit](size-to-circuit-strassen-program.md)
- [Strassen's circuit multiplies $2 \times 2$ matrices](evaluate-to-circuit-strassen-program.md)
- [Strassen's circuit computes the matrix product](is-matrix-multiplication-to-circuit-stra.md)
- [One level of Strassen's recursion](from-blocks-run-strassen-program.md)

## Related topics

- [Communication lower bounds](../../../../TheoryOfComputation/communication-query-and-lower-bounds/communication-complexity/communication-lower-bounds/README.md): the $\Omega(n^3/\sqrt{M})$ bound there assumes every product $A(i,k)B(k,j)$ is evaluated, which Strassen's algorithm avoids.
