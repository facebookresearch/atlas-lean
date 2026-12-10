# Sunflower-lemma polynomial kernel for $d$-Hitting Set

For every fixed positive integer $d$, the Erdős–Rado sunflower lemma yields a polynomial-time kernel for $d$-Hitting Set with at most $d! \, k^d \cdot d$ sets and at most $d! \, k^d \cdot d^2$ elements.

Here an input is a triple $(n,\mathcal F,k)$ with finite universe $\{0,\ldots,n-1\}$, positive parameter $0<k\le n$, and a finite list of subsets of size at most $d$. Each subset lists distinct universe elements; collection entries are counted with multiplicity, and empty subsets are allowed. For each fixed $d$, one total kernelization map and one polynomial $q_d\in\mathbb N[X]$ are chosen before the input. Running time is polynomial in the full input's canonical bitstring length, using binary natural-number encodings and self-delimiting product and list encodings. The output is a valid $d$-Hitting Set instance with positive parameter $k'\le k$ bounded by its universe size. The input has a hitting set of size at most $k$ exactly when the output has one of size at most $k'$. The entire encoded output, including its universe size, element labels and parameter, has length at most $q_d(k)$.

## Statement

Fix a positive integer $d$. Given a family $\mathcal{F}$ of subsets of a finite universe $U$ with $|S| \le d$ for all $S \in \mathcal{F}$ and a parameter $k$ with $1 \le k \le |U|$, the $d$-Hitting Set problem asks whether there exists $H \subseteq U$ of size $|H| \le k$ intersecting every $S \in \mathcal{F}$. There is a polynomial-time kernelization returning an equivalent instance $(U', \mathcal{F}', k')$ whose sets have size at most $d$, whose parameter satisfies $1 \le k' \le k$ and $k' \le |U'|$, and whose encoded length is at most a polynomial $q_d(k)$ fixed with the kernelization, with

$$
|\mathcal{F}'| \le d! \, k^d \cdot d \qquad \text{and} \qquad |U'| \le d! \, k^d \cdot d^2
$$

(implied by Cygan et al., Theorem 2.26 and its proof).

## Sources

- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 2.6 (Theorem 2.26), [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
