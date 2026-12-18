# Sequential specification of a stack with an empty result

A stack starts with the empty sequence of data values. The first position is the
top. The result $\mathsf{empty}$ is distinct from every data value.

- A push of $v$ prepends $v$ and returns an acknowledgement. Equal values may
  occur more than once.
- A pop of a nonempty sequence removes and returns its first value. On the
  empty sequence it returns $\mathsf{empty}$ and leaves the sequence empty.

The specification consists of the finite sequential histories allowed by these
transitions, including their prefixes. Thus it includes the empty history and
may end with an invocation awaiting its response.

## Depends on

- [Prefix-closed and total sequential specifications](sequential-specifications-of-objects.md)
- [Sequential event histories](concurrent-history-operations/sequential.md)

## Related topics

- [Stack push](../../data-structures/linear-structures/stack-with-multipop/push.md)
- [Stack pop](../../data-structures/linear-structures/stack-with-multipop/pop.md)

## Sources

- [B. Dongol and J. Derrick, *Verifying linearizability: A comparative survey*](https://bura.brunel.ac.uk/bitstream/2438/11530/1/Fulltext.pdf), author manuscript of *Verifying Linearisability: A Comparative Survey*, ACM Computing Surveys 48(2), 2015, §2.1, Fig. 2 and preceding text: initial state, stack transitions and reserved result.
- [M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent Objects*](https://cs.brown.edu/~mph/HerlihyW90/p463-herlihy.pdf), ACM TOPLAS 12(3), 1990, §2.1, pp. 467–468: sequential specifications and prefixes.
