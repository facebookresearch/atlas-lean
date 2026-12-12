# Vanishing of a sum of homogeneous tensor contractions

Let $q$ be prime and $1\le D<q$. For $1\le k\le D$, fix $c_k\in\mathbb F_q$ and a family $y^{(k)}_v\in\mathbb F_q$ indexed by the $n$-tuples of nonnegative integers $v$ with $\sum_j v_j=k$, where $n\ge1$. If $w$ is a word of length $k$ in the alphabet $\{1,\ldots,n\}$, let $v(w)_j$ count the occurrences of $j$ in $w$. Define the formal polynomial

$$
F(X_1,\ldots,X_n)=
\sum_{k=1}^{D} c_k \sum_{w\in\{1,\ldots,n\}^k}
 y^{(k)}_{v(w)}\prod_{h=1}^{k} X_{w_h}.
$$

Then $F$ is the zero polynomial in $\mathbb F_q[X_1,\ldots,X_n]$ **if and only if**, for each $k$ with $c_k\ne0$, every entry of $y^{(k)}$ is zero. There is no condition on a family whose scalar $c_k$ is zero.

## Proof sketch

In Arora and Ge's example the word $(1,2,3,2,2,3)$ has content $(1,3,2)$ on the three-letter alphabet. In general the words with content $v$ contribute to a single monomial with multiplicity $k!/\prod_j v_j!$. Since $k\le D<q$, this multiplicity is nonzero in $\mathbb F_q$. Distinct contents give distinct monomials, and terms of different total degrees cannot cancel. This proves the forward implication; the reverse follows term by term.

## Depends on

None.

## Proof depends on

- [Words of given content are counted by the multinomial coefficient](../../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-words-of-content-eq-multinomial.md)

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, equation (11), the word example preceding Lemma 3.4, Lemma 3.4 (pp. 9–10), and its proof in Appendix D (p. 19).
