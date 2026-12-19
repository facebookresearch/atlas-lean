# Path ORAM

Path ORAM stores blocks in a binary tree of small buckets and, on each access, reads and rewrites one random root-to-leaf path; its client stash overflows only with probability exponentially small in the stash size.

**Theorem (Stefanov–van Dijk–Shi–Chan–Fletcher–Ren–Yu–Devadas, 2018).** Let $N \ge 2$ be the number of blocks and $L = \lceil \log_2 N \rceil$. The server stores a binary tree of height $L$ whose nodes are buckets of $Z$ blocks each; the client stores a stash and a position map assigning each block address a leaf of the tree. The invariant is that each block is mapped to a uniformly random leaf and, if not in the stash, lies in some bucket on the path from the root to that leaf. Initially the stash is empty, every bucket holds $Z$ dummy blocks (stored as encryptions of dummies), and the position map assigns independent uniform leaves to all addresses; data is loaded only through write accesses, which are part of the access sequence. To access address $a$, the client reads the whole path to the leaf $x$ currently assigned to $a$ into the stash, remaps $a$ to a fresh uniform leaf, performs the read or write, and writes the path back, greedily placing each stash block as deep as possible on the path consistently with its assigned leaf and bucket capacities. Then, with $Z = 5$, starting from this initial state, for every sequence $\mathbf{a}$ of block addresses (including the initial loading writes) with working set of size at most $N$ and every $R \ge 0$, the probability over the random leaf assignments that the stash holds more than $R$ blocks after the sequence is at most $14 \cdot (0.6002)^R$. Consequently, for $s$ accesses with a stash of capacity $R$, the non-recursive scheme fails (overflows) during some access with probability at most $14 s (0.6002)^R$, which is negligible in $N$ for $s = \mathrm{poly}(N)$ and $R = \omega(\log N)$. Its server storage is $Z(2^{L+1} - 1) < 20N$ blocks, and each access transfers exactly $2Z(L+1) = 10(L+1)$ blocks (reading and writing the $L + 1$ buckets of one path), that is, $O(\log N)$ blocks; the position map of $N$ leaf labels of $L$ bits is stored by the client and charged separately (or stored recursively in smaller ORAMs). Two security statements are distinguished. (i) Address transcript: the sequence of leaves whose paths are accessed consists of independent uniformly random leaves, one per access, whatever the logical addresses and operations; so the leaf-label transcripts of two access sequences of equal length are identically distributed. (ii) Full server view: if the initial tree consists of encrypted dummy blocks, every bucket is stored with all $Z$ slots filled (dummy blocks in empty slots) and every written bucket is re-encrypted under a randomized encryption scheme whose ciphertexts of real and dummy blocks are indistinguishable (IND-CPA), then the server's views (leaf labels together with all ciphertexts read and written) of two equal-length access sequences are computationally indistinguishable, up to the overflow probability above, with one path read and written per access regardless of the operation.

## Expansion

Statement (i) is immediate from the invariant, since the path read at each access is determined by a leaf chosen uniformly and independently at the previous access to that block, and is never reused. Statement (ii) needs encryption in addition: without randomized re-encryption and indistinguishable dummy slots, seeing which slot of the path changes could reveal which block was accessed. The stash bound is the substance of the proof, and it depends on the initial state. Starting instead with all $N$ real blocks in the stash, one access can place at most $Z(L+1)$ of them, so the stash would exceed $R$ with probability $1$ for suitable $N$ and $R$. One compares the scheme with an infinite-bucket variant followed by a greedy post-processing, shows that the two have identical stash usage, and characterizes overflow beyond $R$ by the existence of a rooted subtree whose buckets contain more blocks than their total capacity plus $R$. A worst-case address pattern is identified, and the number of blocks in each subtree is bounded by moment generating functions of sums of independent geometric-type variables, followed by a union bound over subtrees counted by Catalan numbers, which produces the constants $14$ and $0.6002$ for $Z = 5$.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree-based oblivious RAM with buckets, a position map and a stash, and the security definitions for equal-length access sequences (leaf-label transcript and full encrypted server view).
- IND-CPA randomized encryption and dummy-block padding of buckets.
- The infinite-bucket comparison and the characterization of stash overflow by overfull rooted subtrees.
- Chernoff-type bounds via moment generating functions and counting of rooted subtrees.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Sources

- E. Stefanov, M. van Dijk, E. Shi, T.-H. H. Chan, C. Fletcher, L. Ren, X. Yu and S. Devadas, "Path ORAM: an extremely simple oblivious RAM protocol", *Journal of the ACM* 65(4) (2018), Article 18, [https://doi.org/10.1145/3177872](https://doi.org/10.1145/3177872) (the protocol, its initialization (§3.4) and its encryption and dummy-block conventions in §3, and the stash bound with $Z = 5$ and its corollary in §5).
