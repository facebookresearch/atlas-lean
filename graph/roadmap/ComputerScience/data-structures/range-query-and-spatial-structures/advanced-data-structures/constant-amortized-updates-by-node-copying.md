# Node copying gives constant amortized update cost for partial persistence

Consider a linked structure with fixed node layout and a fixed number of named entry pointers. Suppose at most a fixed constant $p$ pointer fields point to any one node throughout the execution, including the intermediate states of an update. Use unit-cost field operations, address and version-stamp comparisons, and indexing by version. Starting from the empty structure, the node-copying method preserves access to every published version while updating only the latest one. It uses $O(1)$ worst-case time per access step and $O(1)$ amortized time and extra space per primitive update step. The constants may depend on the layout and $p$. Assume every update operation that publishes a version performs at least one primitive update step, which absorbs the constant time and space to record that version's entry pointers. A single update can cause a chain of copies; the bound does not give a worst-case constant slowdown for every update operation.

## Depends on

- [Partially persistent linked structures](partially-persistent-linked-structures.md)

## Proof depends on

- [Potential method: amortized costs bound actual costs](../../amortized-persistent-and-concurrent-structures/amortized-analysis/sum-cost-le-sum-amortized-cost.md)

## Proof sketch

Keep a fixed number $e\ge p$ of extra pointer slots in each record, and keep inverse pointers for the latest structure. An extra pointer stores its field name, value and version stamp. Record the entry pointers of each published version in arrays indexed by version. From the queried version's entry record, each pointer step selects the newest value of the requested field stamped no later than the version (the original pointers have the record's creation stamp). There are only constantly many slots to examine. For an update, put a changed pointer in a free slot when possible. When the record must be copied, initialize the new copy with the newest field values, and redirect latest-version incoming pointers to it. This can force more copies. A change to an information field likewise copies an older record if necessary. The redirects are written for the new version; the old entry pointers and old field values remain available.

For the accounting, let $V$ be the number of live records (the newest copy of each underlying node) and $U$ the number of unused extra slots in live records. The potential $(eV-U)/(e-p+1)$ is nonnegative and initially zero. For an update operation with $u$ primitive update steps, the direct steps contribute $O(u)$ amortized cost and leave at most $t\le u$ copies whose incoming pointers still need redirection. If that redirection creates $k$ more copies, it processes $t+k$ copies in all. At most $p(t+k)-k$ extra slots are used: each additional copy replaces at least one otherwise necessary slot insertion by an original pointer field. Each of the $k$ additional copies replaces a full live record with one with empty extra slots. The amortized number of copies in the redirection phase is therefore at most

$$
k+\frac{p(t+k)-k-ek}{e-p+1}=\frac{pt}{e-p+1}=O(t).
$$

With bounded layout and in-degree, each copy and its pointer maintenance take constant time and space. Summing over the sequence gives the amortized update bounds, independently of the number of accesses to older versions.

## Sources

The node-copying construction and its amortized analysis are in [§2 and §2.3.1–2.3.4 of the first source](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf).

- J. R. Driscoll, N. Sarnak, D. D. Sleator and R. E. Tarjan, "Making data structures persistent", *Journal of Computer and System Sciences* 38(1):86–124, 1989
- E. Demaine, *Advanced Data Structures*, MIT 6.851 lecture notes, Spring 2012
