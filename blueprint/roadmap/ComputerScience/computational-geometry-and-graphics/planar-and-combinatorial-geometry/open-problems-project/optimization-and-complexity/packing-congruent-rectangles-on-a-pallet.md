# Packing congruent rectangles on a pallet

**Question as posed (TOPP 55).** Given the dimensions $A\times B$ of a large rectangle, the dimensions $a\times b$ of a small rectangle, and an integer $n$, decide whether $n$ copies of the small rectangle, each placed axis-parallel in either orientation with disjoint interiors, fit inside the large rectangle. What is the computational complexity of this decision problem?

## Depends on

- [The complexity class NP](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)

The two side lengths of each rectangle and the two allowed axis-aligned orientations.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify the encoding of the copy count and the side lengths. For the membership-in-NP question raised by TOPP, measure the size of a proposed packing certificate against that encoded input length.

## Sources

- [The Open Problems Project, problem 55](https://topp.openproblem.net/p55).
