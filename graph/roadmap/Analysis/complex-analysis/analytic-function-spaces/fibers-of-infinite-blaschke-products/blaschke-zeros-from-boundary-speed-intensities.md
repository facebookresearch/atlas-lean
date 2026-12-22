# Blaschke zeros from boundary-speed intensities

For a finite Blaschke product of known degree $N\ge1$, that is $B(z)=c\prod_{i=1}^N(z-a_i)/(1-\bar a_iz)$ with $|c|=1$, let $A=(a_1,\ldots,a_N)$ be its unordered zeros, counted with multiplicity in the open unit disc. Write $B(e^{it})=e^{i\beta(t)}$ with a continuous argument lift. Only the **squared magnitudes** of the angular-speed Fourier coefficients are measured:

$$I_k=\left|\int_0^{2\pi}e^{ikt}\beta'(t)\,\frac{dt}{2\pi}\right|^2,\qquad 1\le k\le N^2.$$

These data determine the multiset of all $N^2$ ordered products $a_i\bar a_j$, including repeated and zero entries. They therefore determine all higher intensities. Conversely that product multiset is a complete invariant of these observations. The absolute radii of the zeros themselves are always recoverable. The following finite range test enumerates **every** zero multiset modulo common rotation; reflection pairs may be identified if desired. An overall unimodular factor in $B$ is unobservable. No minimality of the count $N^2$ is asserted.

1. Reject nonreal or negative readings. For any list of $m$ candidate power sums $s_1,\ldots,s_m$, use $c_0=1$, $c_j=-j^{-1}\sum_{k=1}^j c_{j-k}s_k$ to form $P_m(w)=\sum_{j=0}^m c_j w^{m-j}$. Take as $D$ the multiset of roots of $P_{N^2}$ made from the $I_k$.
2. For $1\le k\le N$ form $s_k=(\sum_{u\in D}|u|^k)^{1/2}$, using the nonnegative root. The roots of $P_N$ made from these $s_k$ must be real numbers in $[0,1)$; sort them as $r_1\ge\cdots\ge r_N$. Reject otherwise. If $r_1=0$, accept just the all-zero multiset when $D$ contains only zeros.
3. Otherwise fix $a_1=r_1$. For every other $i$, try all values $a_i=u/r_1$ with $u\in D$ and $|u|=r_1r_i$. Retain exactly the candidates whose entire ordered product multiset, with multiplicities, equals $D$. Accept precisely when some candidate survives. Discard repeated answers; the full set of products $B$ is obtained by restoring rotations and the free output phase.

**Separation, ambiguity and conditioning.** Suppose all $r_i>0$ and the numbers $r_i r_j$ for $i\le j$ are pairwise distinct. Then the zeros are unique up to $O(2)$, i.e. a common rotation and possibly complex conjugation, and permutation. The separation is of **radii**, not complex product points: $a_i\bar a_j$ and $a_j\bar a_i$ may coincide. Without such a hypothesis, even measurements at every positive index can agree for configurations not related by these symmetries.

At a fixed reference configuration satisfying the separation condition the following bounds are local and **pairwise**. Define the matching distance by minimizing $\max_i|a_i-Oa'_{\pi(i)}|$ over $O\in O(2)$ and permutations $\pi$, and put $\epsilon=\max_{k\le N^2,\,k\ge1}|I_k-I'_k|$. For all pairs in a sufficiently small neighborhood of the reference orbit, the distance is at most $C\sqrt\epsilon$. If the reference zeros span the real plane, the bound improves to $C\epsilon$. At any reference lying on one line through the origin with $N\ge2$ and separated positive radii, no exponent greater than $1/2$ is possible even if one input is the fixed reference. Constants and neighborhoods may depend on the reference and on $N$.

## Depends on

- [Blaschke factors](blaschke-factor.md)

## Proof depends on

- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [Newton's recurrence for the power sums of a polynomial](../../../../Algebra/polynomials/deep-power-sum-congruences/poly-power-sum-succ.md)
- [Residue theorem for a simple closed curve](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)

## Expansion

A good expansion links:

- a page defining finite Blaschke products of degree $N$, a unimodular constant times $N$ factors $(z-a)/(1-\bar az)$ with $|a|<1$;
- a page stating that the boundary angular speed of such a product is $\beta'(t)=\sum_i(1-|a_i|^2)/|e^{it}-a_i|^2$, with $k$-th coefficient $\sum_ia_i^k$ for $k\ge1$ in the convention above (the Poisson kernel's angular expansion is Ivrii, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229);
- a page stating that the first $m$ power sums of $m$ complex numbers determine them as a multiset;
- a page stating that two finite families of vectors in $\mathbb R^2$ with the same Gram matrix differ by an element of $O(2)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.19) and (4.5.21)–(4.5.22), printed p. 162, for the complex Fourier conventions; §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the Poisson kernel. The main result is derived here.
