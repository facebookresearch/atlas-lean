# Mathematical models of computer systems: core results

Whole computers described by mathematical objects: machines as state transition systems, layers related by simulation, resources shared among jobs, and laws that hold for any system of a given kind.

Mathematics Subject Classification (MSC2020): 68M01.

## Depends on

- [Instruction step of a three-bit accumulator](digital-computer-design/accumulator-instruction-step.md)
- [A three-bit datapath realizes the accumulator trace](digital-computer-design/accumulator-trace.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Computer as a state machine with fetch, decode and execute steps
2. Trace inclusion from a simulation relating each completed instruction to one architectural transition and internal steps to stuttering
3. Projection of a shared-memory interleaving onto thread traces under sequential consistency
4. Correctness of two-stage address translation by composition of guest and host partial page maps
5. Step-for-step simulation of a stored program by a fetch–decode–execute interpreter
6. Average access time in a memory hierarchy from conditional hit probabilities and incremental latencies
7. Preservation of cache inclusion under lower-level eviction with back-invalidation

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Clocked digital datapaths](digital-computer-design/README.md)
- [Os resource management](os-resource-management/README.md)
- [Random-access machines](../../TheoryOfComputation/equivalence-of-models/random-access-machines/README.md)
- [Memory-hierarchy algorithms](../memory-hierarchy-algorithms/README.md)
- [Parallel performance models](../parallel-algorithms/parallel-performance-models/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 68M01, for the scope of the subject.
