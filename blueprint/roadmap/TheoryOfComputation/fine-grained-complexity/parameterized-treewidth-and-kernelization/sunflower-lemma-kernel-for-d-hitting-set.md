# Sunflower-lemma polynomial kernel for $d$-Hitting Set

For every fixed positive integer `$d$`, the Erdős–Rado sunflower lemma yields a polynomial-time kernel for `$d$`-Hitting Set with at most `$d! \, k^d \cdot d$` sets and at most `$d! \, k^d \cdot d^2$` elements.

Here an input is a triple `$(n,\mathcal F,k)$` with finite universe `$\{0,\ldots,n-1\}$`, positive parameter `$0<k\le n$`, and a finite list of subsets of size at most `$d$`. Each subset lists distinct universe elements; collection entries are counted with multiplicity, and empty subsets are allowed. For each fixed `$d$`, one total kernelization map and one polynomial `$q_d\in\mathbb N[X]$` are chosen before the input. Running time is polynomial in the full input's canonical bitstring length, using binary natural-number encodings and self-delimiting product and list encodings. The output is a valid `$d$`-Hitting Set instance with positive parameter `$k'\le k$` bounded by its universe size. The input has a hitting set of size at most `$k$` exactly when the output has one of size at most `$k'$`. The entire encoded output, including its universe size, element labels and parameter, has length at most `$q_d(k)$`.

## Statement

Fix a positive integer $d$. Given a family $\mathcal{F}$ of subsets of a finite universe $U$ with $|S| \le d$ for all $S \in \mathcal{F}$ and a parameter $k \ge 1$, the $d$-Hitting Set problem asks whether there exists $H \subseteq U$ of size $|H| \le k$ intersecting every $S \in \mathcal{F}$. There is a polynomial-time kernelization returning an equivalent instance $(U', \mathcal{F}', k)$ with

$$
|\mathcal{F}'| \le d! \, k^d \cdot d \qquad \text{and} \qquad |U'| \le d! \, k^d \cdot d^2
$$

(Cygan et al., Theorem 2.26 and its proof).

## Proof

Treat each set size $\ell \le d$ separately. Whenever more than $\ell! \, k^\ell$ sets of $\mathcal{F}$ have size exactly $\ell$, the constructive proof of the Erdős–Rado sunflower lemma finds in polynomial time a sunflower $\mathcal{S} = \{S_1, \dots, S_{k+1}\} \subseteq \mathcal{F}$ of $k + 1$ sets with common core $C = S_i \cap S_j$ ($i \ne j$). Any hitting set $H$ of size at most $k$ cannot hit all $k + 1$ pairwise-disjoint petals $S_i \setminus C$ individually, so $H$ must intersect the core $C$. If $C = \emptyset$, the $k + 1$ sets are pairwise disjoint and the instance is immediately a no-instance; otherwise, replacing the entire sunflower $\mathcal{S}$ in $\mathcal{F}$ by the single core set $C$ preserves the existence of a size-$k$ hitting set (since hitting $C$ automatically hits every $S_i \in \mathcal{S}$) and strictly decreases $|\mathcal{F}|$. Repeating until at most $\ell! \, k^\ell \le d! \, k^d$ sets have size $\ell$, for every $\ell \le d$, leaves at most $d! \, k^d \cdot d$ sets; each has at most $d$ elements, so discarding the elements of $U$ in no set leaves at most $d! \, k^d \cdot d^2$ elements.

## Expansion

Statement prerequisites:

- [Parameterized problems](../../complexity-classes/parameterized-complexity/param-problem.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)

Proof prerequisites:

- [Parameterized problems](../../complexity-classes/parameterized-complexity/param-problem.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)
- [Erdős–Rado sunflower lemma](../../../Combinatorics/extremal-set-theory/intersecting-families/sunflower-lemma/exists-is-delta-system.md)

## Sources

- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 2.6 (Theorem 2.26), [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
