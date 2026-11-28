# CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves) is NP-complete

CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves) is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

The machine is the one of Garey and Johnson (1979), [PO4]: an operation at a vertex with two operands may take either of them from the register, the other from memory. Garey and Johnson credit the restriction to shared vertices with arcs only to leaves to Aho, Johnson and Ullman (1977), whose machine takes the operands of an operation in a fixed order; #10191 tracks the hardness argument for the either-operand model.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves) belongs to NP](one-register-code-generation-shared-leaf-4-2.md), and [SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves)](sat-dec-poly-many-one-red-one-register-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves) is as a decision problem](one-register-code-generation-shared-leaf-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves) belongs to NP](one-register-code-generation-shared-leaf-4-2.md)
- [SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE (shared vertices have arcs only to leaves)](sat-dec-poly-many-one-red-one-register-c.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [PO4]; Aho, Johnson and Ullman (1977).
