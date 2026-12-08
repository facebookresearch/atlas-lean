# Succinct rank/select, wavelet trees and lock-free queues

Succinct bitvectors support constant-time rank and select in $n + o(n)$ bits and generalize to wavelet trees over arbitrary alphabets; lock-free concurrent queues and lists achieve linearizability without locks via compare-and-swap.

## Expansion

Break into Jacobson's rank/select structure, wavelet trees and range-quantile queries, and linearizability and lock-freedom of the Michael–Scott queue and Harris linked list.

## Sources

- Gonzalo Navarro, *Compact Data Structures: A Practical Approach*, Cambridge University Press, 2016.
- Maurice Herlihy and Nir Shavit, *The Art of Multiprocessor Programming*, 2nd edition, Morgan Kaufmann, 2020.
