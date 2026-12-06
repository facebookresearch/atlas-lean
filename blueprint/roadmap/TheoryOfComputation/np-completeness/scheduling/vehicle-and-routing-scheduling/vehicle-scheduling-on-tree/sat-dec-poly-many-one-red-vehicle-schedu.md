# SAT reduces to VEHICLE SCHEDULING ON TREE

There is a polynomial-time many-one reduction from SAT to the VEHICLE SCHEDULING ON TREE decision problem that preserves the decision on every bit string.

Karuno, Nagamochi and Ibaraki prove the problem NP-hard, and Nagamochi, Mochizuki and Ibaraki prove it strongly NP-hard, already with symmetric travel times and zero handling times. Strong NP-hardness does not follow from a reduction from PARTITION, which is only weakly NP-hard (unless P = NP), so a proof along those lines starts from a strongly NP-hard problem such as 3-PARTITION, which needs to be NP-complete first.

## Depends on

- [Polynomial-time many-one reduction](../../../cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [SAT as a decision problem](../../../cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [VEHICLE SCHEDULING ON TREE as a decision problem](vehicle-scheduling-on-tree-dec.md)

## Proof depends on

- [3-PARTITION is NP-complete](../../../number-and-packing-problems/3-partition-problem/three-partition-np-complete.md)

## Sources

- Y. Karuno, H. Nagamochi and T. Ibaraki, "Vehicle scheduling on a tree with release and handling times", Proc. 4th ISAAC, Lecture Notes in Computer Science 762 (1993), 486-495, doi:10.1007/3-540-57568-5_280.
- H. Nagamochi, K. Mochizuki and T. Ibaraki, "Complexity of the single vehicle scheduling problem on graphs", *INFOR* 35(4) (1997), 256-276, doi:10.1080/03155986.1997.11732334.
