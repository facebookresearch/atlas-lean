# Oblivious sorting with a fixed access pattern

For this definition the input size $n$ may be zero. Consider a RAM algorithm that sorts $n$ records by keys in a linear order. Its output must contain the input records with their multiplicities, in nondecreasing key order. No order is prescribed among records with equal keys. For $n=0$ the output is empty.

The sort has a **fixed access pattern** if for each input size $n$ there is a single sequence of memory addresses that the algorithm visits, in order, on every input of that size. The record values can affect which record ends up at an address, but not which address is visited next. This is the sense of *oblivious sort* used here.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

None.

## Sources

- [Z. Chang, D. Xie and F. Li, *Oblivious RAM: A Dissection and Experimental Evaluation*, Proceedings of the VLDB Endowment 9(12), 2016](https://users.cs.utah.edu/~lifeifei/papers/oramvldb16.pdf), §3, PDF pp. 2–3 (fixed access order and sorting blocks by their attached keys).
- [G. Asharov, T.-H. H. Chan, K. Nayak, R. Pass, L. Ren and E. Shi, *Bucket Oblivious Sort: An Extremely Simple Oblivious Sort*, SOSA 2020](https://elaineshi.com/docs/bucket-osort.pdf), §2, PDF p. 3 (the sorted output as a permutation of the input; the fixed address sequence here is the convention of Chang, Xie and Li).
