# Pairwise summation order

Given an ordered list of $n\ge1$ inputs, add adjacent disjoint pairs in one stage: the first and second inputs form the first pair, the third and fourth form the next, and so on. If the length is odd, carry the last input forward unchanged; it is not added to zero. Repeat on the resulting list until one value remains. A singleton is returned unchanged. The resulting binary summation tree has height $\lceil\log_2 n\rceil$.

For six inputs the parentheses are $((x_1+x_2)+(x_3+x_4))+(x_5+x_6)$. Additions within a stage can be performed in parallel. Each plus sign denotes one application of the chosen addition, not permission to reassociate the expression.

## Depends on

- [Binary summation tree](summation-tree.md)

## Proof depends on

None.

## Sources

- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* **14** (1993), 783–799, §3, p. 788 (definition, odd input, number of stages and six-input example).
- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2, paragraph after Definition 2.1 (height).
