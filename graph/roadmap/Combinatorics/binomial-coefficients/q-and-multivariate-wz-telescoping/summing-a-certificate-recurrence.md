# Summing a certificate recurrence over a multisum domain

A certificate recurrence annihilating the summand annihilates the sum, provided the summand is admissible and summable with respect to it: admissibility is the zone of zeros around the support that lets the delta parts telescope away, and summability is that the sums involved exist.

Let $F(n, \mathbf{k})$ be defined on a set $D \subset \mathbb{Z}^{r+1}$, write $\mathrm{Supp}_F(n)$ for the support of $F(n, \cdot)$, let $N_F$ be the set of $n$ for which $F(n, \cdot)$ is considered, and let

$$
P = \sum_{i=0}^{I} \sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k})\, N^i \mathbf{K}^{\mathbf{j}}
$$

be a recurrence operator with shifts $i \le I$ in $n$ and $\mathbf{j} \le \mathbf{J}$ in $\mathbf{k}$, and let $\mathrm{Summ}_{F, I, \mathbf{J}}(n)$ be the summation range over which the recurrence is summed.

**Definition (Wegschaider, Definition 3.4).** $F$ is **summable** with respect to $P$ when $n + 1 \in N_F$ for every $n \in N_F$ and all the sums $\sum_{\mathbf{k} \in \mathrm{Summ}_{F, I, \mathbf{J}}(n)} P\, F(n, \mathbf{k})$ exist; it is **admissible** with respect to $P$ when

$$
\mathrm{Supp}_F(n + i) - \mathbf{j} \subset \mathrm{Summ}_{F, I, \mathbf{J}}(n)
\qquad \text{for all } n \in N_F,\ i \in [0 \mathinner{.\,.} I],\ \mathbf{j} \le \mathbf{J}.
$$

Admissibility is the important one: it guarantees a zone of zeros around the support wide enough for every shift the recurrence uses. Summability matters only when the support is infinite; a function defined everywhere with compact support is summable and admissible with respect to every recurrence, and the definition also covers convergent infinite sums and formal power series.

**Theorem (Wegschaider, Theorem 3.5).** Let $F(n, \mathbf{k})$, defined on $D \subset \mathbb{Z}^{r+1}$, be annihilated by a nontrivial certificate recurrence operator $P = S_0(n, N) + \sum_{l=1}^{r} (K_l - 1) S_l \in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle$, and let $F$ be summable and admissible with respect to $P$ expanded to normal form. Then the sum

$$
f(n) = \sum_{\mathbf{k} \in \mathrm{Supp}_F(n)} F(n, \mathbf{k}),
$$

defined on $N_F$, is annihilated by the principal part $S_0(n, N) \in R[n]\langle N\rangle$.

This is what a $\mathbf{k}$-free recurrence by itself does not give: summing a $\mathbf{k}$-free recurrence yields the relation $\sum_i \bigl(\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n)\bigr) f(n + i) = 0$, whose coefficients may all vanish, leaving no recurrence at all, whereas the principal part of a certificate recurrence is nontrivial by definition.

**Theorem (Wegschaider, Theorem 3.6).** Let $F(n, \mathbf{k})$ be a proper hypergeometric function and let $S(n)$ be a summation range of the kind the source defines, which need not be the support of the summand. Then $\sum_{\mathbf{k} \in S(n)} F(n, \mathbf{k})$ satisfies a homogeneous linear recurrence relation with polynomial coefficients.

Sums over a range other than the support, such as a simplicial range $0 \le k_1 \le k_2 \le n$, fall outside the standard framework: the recurrence can still be summed, but the result is usually inhomogeneous, and since telescoping removes only one summation sign the inhomogeneous parts are themselves sums. The theorem says that homogeneity can nonetheless be restored, by introducing a new parameter into the summand, often inside a factorial already present, so that the modified sum has standard boundary conditions.

## Depends on

- [Certificate recurrences from k-free recurrences](certificate-recurrence-from-k-free-recurrence.md)
- [Proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)
- [Sister Celine's recurrence theorem for definite hypergeometric sums](../wilf-zeilberger-creative-telescoping/sister-celine-definite-sum-recurrence.md)

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Sections 3.3 and 3.4, Definition 3.4, Theorem 3.5 and Theorem 3.6 with the discussion of nonstandard boundary conditions.
