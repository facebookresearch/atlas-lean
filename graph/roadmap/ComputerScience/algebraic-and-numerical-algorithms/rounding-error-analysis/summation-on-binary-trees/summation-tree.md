# Binary summation tree

A computational tree for summing $n\ge1$ inputs $x_1,\ldots,x_n$ is a rooted binary tree with one leaf for each input occurrence. Each internal vertex has two children and represents their addition. Its exact partial sum is the sum of the two children's exact values; the root represents the sum of all the inputs. There are $n$ leaves and $n-1$ internal vertices. Equal input values still occupy separate leaves.

The height of a vertex is the number of edges on a longest downward path from it to a leaf. Thus leaves have height zero, and the height of the tree is that of its root. For $n=1$ the sole vertex is both leaf and root and returns its input. For sequential summation, which adds one new input to the running sum at each step, the height is $n-1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* **155** (2023), 83–119; [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2, Algorithm 2.1, Definition 2.1 and Figure 1.
