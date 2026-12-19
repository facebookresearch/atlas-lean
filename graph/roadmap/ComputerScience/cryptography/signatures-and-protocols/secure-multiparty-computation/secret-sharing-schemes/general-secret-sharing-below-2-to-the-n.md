# Secret sharing for general access structures below $2^n$

Liu and Vaikuntanathan gave the first secret-sharing schemes for arbitrary access structures on $n$ parties with share size $2^{cn}$ for a constant $c < 1$, breaking the long-standing barrier of share size close to $2^n$.

**Theorem (Liu–Vaikuntanathan, 2018).** An access structure on a set $P$ of $n$ parties is a monotone family $\Gamma$ of subsets of $P$ with $\emptyset \notin \Gamma$ and $P \in \Gamma$. A perfect secret-sharing scheme for $\Gamma$ and one-bit secrets gives each party a share so that every set in $\Gamma$ determines the secret and every set outside $\Gamma$ obtains shares independent of the secret; the share size is the maximum number of bits of a share. Then: (a) every access structure on $n$ parties has a perfect secret-sharing scheme for one-bit secrets with share size $2^{0.994 n + o(n)}$; (b) every access structure on $n$ parties has a linear secret-sharing scheme, over a finite field, with share size $2^{0.999 n + o(n)}$. The constructions are not efficient in general, since they may depend on the whole access structure.

## Expansion

The schemes combine two ingredients. First, a decomposition of an arbitrary access structure into a combination of slice access structures, determined by the minimal authorized sets of a fixed size $k$, together with a recursive treatment of structures of other sizes. Second, a conditional disclosure of secrets protocol for arbitrary predicates on inputs of length $N$ with communication $2^{O(\sqrt{\log N \log \log N})}$, due to Liu, Vaikuntanathan and Wee, which is used to share secrets for slice structures more cheaply than by the formula-based method. Balancing the cost of the slices against the size of the recursion gives the exponents $0.994$ in general and $0.999$ for linear schemes, the latter using a linear conditional disclosure protocol with larger communication.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone access structures with the conventions $\emptyset \notin \Gamma$ and $P \in \Gamma$, perfect secret sharing and share size.
- Conditional disclosure of secrets for general predicates with subpolynomial communication.
- Slice decompositions of access structures and the recursion that combines them.

## Depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)

## Proof depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)
- [Monotone span programs and linear secret sharing](monotone-span-programs.md)

## Sources

- T. Liu and V. Vaikuntanathan, "Breaking the circuit-size barrier in secret sharing", Proc. 50th ACM STOC (2018), 699–708, [https://doi.org/10.1145/3188745.3188936](https://doi.org/10.1145/3188745.3188936) (the main theorems on general and linear secret sharing and their constructions).
