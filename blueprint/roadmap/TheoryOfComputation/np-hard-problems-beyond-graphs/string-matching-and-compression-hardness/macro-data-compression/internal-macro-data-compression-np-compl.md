# INTERNAL MACRO DATA COMPRESSION is NP-complete

An instance of macro data compression is a quadruple $(k, s, h, B)$ of a natural number $k$ (the alphabet is $\{0, \dots, k - 1\}$), a finite string $s$ of natural numbers, a pointer cost $h \in \mathbb{N}$ and a bound $B \in \mathbb{N}$. An instance $(k, s, h, B)$ is well-formed when every letter of $s$ is below $k$, $h \ge 1$ and $B \ge 1$. A macro string is a finite string of macro symbols, each either a letter $a$ for some $a \in \mathbb{N}$ or a pointer $p_{j+1}$ with index $j \in \mathbb{N}$; letters and pointers are distinct symbols. For $k, m \in \mathbb{N}$, a macro string is over $(k, m)$ when each of its letters is below $k$ and each of its pointers is one of $p_1, \dots, p_m$. Write $|u|$ for the length of a macro string $u$ and $\pi(u)$ for the number of occurrences of pointers in $u$. For a pointer assignment $\sigma$, sending every pointer to a macro string, a replacement step turns $x\, p\, y$, where $p$ is one occurrence of a pointer, into $x\, \sigma(p)\, y$; write $u \Rightarrow^*_\sigma v$ when $v$ arises from $u$ by finitely many (possibly zero) replacement steps. A string over $\mathbb{N}$ is read as the macro string of its letters.

An instance $(k, s, h, B)$ of internal macro data compression is feasible when there is a macro string $C$ over $(k, |s|)$ with

$$|C| + (h \mathbin{\dot{-}} 1)\,\pi(C) \le B$$

and a pointer assignment $\sigma$ such that $\sigma(p_j)$ is a contiguous substring of $C$ for every $j = 1, \dots, |s|$ and $C \Rightarrow^*_\sigma s$: the string $C$ serves as both the compressed string and the dictionary string. Here $\dot{-}$ is truncated subtraction on $\mathbb{N}$.

The INTERNAL MACRO DATA COMPRESSION decision problem accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding, to an instance $(k, s, h, B)$ that is well-formed and feasible. Bitstrings that do not decode to an instance are rejected.

The INTERNAL MACRO DATA COMPRESSION decision problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERNAL MACRO DATA COMPRESSION belongs to NP](internal-macro-data-compression-mem-np.md), and [SAT reduces to INTERNAL MACRO DATA COMPRESSION](sat-dec-poly-many-one-red-internal-macro-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The INTERNAL MACRO DATA COMPRESSION decision problem](internal-macro-data-compression-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERNAL MACRO DATA COMPRESSION belongs to NP](internal-macro-data-compression-mem-np.md)
- [SAT reduces to INTERNAL MACRO DATA COMPRESSION](sat-dec-poly-many-one-red-internal-macro-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR23] INTERNAL MACRO DATA COMPRESSION, p. 232.
- J. A. Storer and T. G. Szymanski, "Data compression via textual substitution", Journal of the ACM 29 (1982), 928-951, doi:10.1145/322344.322346.
