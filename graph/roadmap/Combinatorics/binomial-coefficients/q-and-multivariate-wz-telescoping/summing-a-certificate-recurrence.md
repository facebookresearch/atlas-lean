# Summing a certificate recurrence over a multisum domain

A certificate recurrence annihilating the summand annihilates the sum, provided the summand is admissible and summable with respect to it: admissibility is the zone of zeros around the support that lets the delta parts telescope away, and summability is that the sums involved exist.

Let $F(n, \mathbf{k})$ be defined on a set $D \subset \mathbb{Z}^{r+1}$ and let

$$
P = \sum_{i=0}^{I} \sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k})\, N^i \mathbf{K}^{\mathbf{j}}
\in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle
$$

be a recurrence operator of order $I \in \mathbb{N}_0$ in $n$ and $\mathbf{J} \in \mathbb{N}_0^r$ in $\mathbf{k}$, the sum over $\mathbf{j}$ running over $\mathbf{0} \le \mathbf{j} \le \mathbf{J}$.

**Definition (Wegschaider, Definition 3.4).** The **range of $n$** is

$$
N_F = \{n \in \mathbb{Z} \mid \text{for every } i \in [0 \mathinner{.\,.} I] \text{ there is a } \mathbf{k} \text{ with } (n + i, \mathbf{k}) \in D\},
$$

and for $n \in N_F$ the **support** and the **summation range** of $F$ are

$$
\mathrm{Supp}_F(n) = \{\mathbf{k} \mid (n, \mathbf{k}) \in D \text{ and } F(n, \mathbf{k}) \ne 0\},
$$

$$
\mathrm{Summ}_{F, I, \mathbf{J}}(n) = \{\mathbf{k} \mid (n + i, \mathbf{k} + \mathbf{j}) \in D \text{ for all } i \in [0 \mathinner{.\,.} I] \text{ and } \mathbf{0} \le \mathbf{j} \le \mathbf{J}\},
$$

so the summation range is exactly the set of $\mathbf{k}$ at which every shift the recurrence uses is defined. $F$ is **summable** with respect to $P$ when $n + 1 \in N_F$ for every $n \in N_F$ and all the sums $\sum_{\mathbf{k} \in \mathrm{Summ}_{F, I, \mathbf{J}}(n)} P\, F(n, \mathbf{k})$ exist; it is **admissible** with respect to $P$ when

$$
\mathrm{Supp}_F(n + i) - \mathbf{j} \subset \mathrm{Summ}_{F, I, \mathbf{J}}(n)
\qquad \text{for all } n \in N_F,\ i \in [0 \mathinner{.\,.} I],\ \mathbf{0} \le \mathbf{j} \le \mathbf{J}.
$$

Admissibility is the important one: it guarantees a zone of zeros around the support wide enough for every shift the recurrence uses. Summability matters only when the support is infinite; a function defined everywhere with compact support is summable and admissible with respect to every recurrence, and the definition also covers convergent infinite sums and formal power series.

**Theorem (Wegschaider, Theorem 3.5).** Let $F(n, \mathbf{k})$, defined on $D \subset \mathbb{Z}^{r+1}$, be annihilated by a nontrivial certificate recurrence operator $P = S_0(n, N) + \sum_{l=1}^{r} (K_l - 1) S_l \in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle$, and let $F$ be summable and admissible with respect to $P$ expanded to normal form. Then the sum

$$
f(n) = \sum_{\mathbf{k} \in \mathrm{Supp}_F(n)} F(n, \mathbf{k}),
$$

defined on $N_F$, is annihilated by the principal part $S_0(n, N) \in R[n]\langle N\rangle$.

This is what a $\mathbf{k}$-free recurrence by itself does not give: summing a $\mathbf{k}$-free recurrence yields the relation $\sum_i \bigl(\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n)\bigr) f(n + i) = 0$, whose coefficients may all vanish, leaving no recurrence at all, whereas the principal part of a certificate recurrence is nonzero by hypothesis.

**Theorem (Wegschaider, Theorem 3.6).** Let $F_t(n, \mathbf{k})$ be a proper hypergeometric function and let the summation range be a convex set

$$
S(n) = \{\mathbf{k} \in \mathbb{Z}^r \mid f_i n + \mathbf{g}_i \cdot \mathbf{k} + h_i \ge 0 \text{ for } i \in [1 \mathinner{.\,.} M]\},
$$

with $M \in \mathbb{N}$, $f_i \in \mathbb{Z}$, $\mathbf{g}_i \in \mathbb{Z}^r$ and $h_i \in \mathbb{Z}$ (the source writes $h_i \in \mathbb{C}$; the inequality asks them to be real, and replacing a real $h_i$ by $\lfloor h_i \rfloor$ leaves $S(n)$ unchanged), on which $F_t$ is well defined and which is finite for every $n$; it need not be the support of the summand. Then $\sum_{\mathbf{k} \in S(n)} F_t(n, \mathbf{k})$ satisfies a nontrivial homogeneous linear recurrence relation with polynomial coefficients.

The finiteness hypothesis and the nontriviality of the conclusion are both left implicit by the source. Of the conclusion it says, in the same section: "using $k$-free recurrences, we can always find a homogeneous recurrence relation for a nonstandard sum of this type", having noted of the $\varepsilon$-cleared recurrence that "the recurrence is nontrivial (if $\varepsilon$ divides every term of the recurrence then it can be cancelled), but it might happen that the principal part of a certificate recurrence vanishes (although this was never observed)".

Sums over a range other than the support, such as a simplicial range $0 \le k_1 \le k_2 \le n$, fall outside the standard framework: the recurrence can still be summed, but the result is usually inhomogeneous, and since telescoping removes only one summation sign the inhomogeneous parts are themselves sums. The theorem says that homogeneity can nonetheless be restored. The source's construction introduces a parameter $\varepsilon$: every numerator factorial of $t$ that would be a factorial of a nonpositive integer somewhere is shifted by $\varepsilon$, the term is multiplied by $\prod_{i=1}^{M} \Gamma(f_i n + \mathbf{g}_i \cdot \mathbf{k} + h_i + \varepsilon + 1)/\Gamma(f_i n + \mathbf{g}_i \cdot \mathbf{k} + h_i + 1)$, and the limit as $\varepsilon \to 0$ is $F_t$ on $S(n)$ and $0$ outside it. That function's sum has standard boundary conditions, so a recurrence for it, obtained by setting $\varepsilon$ to zero in a recurrence for the perturbed term, is a homogeneous recurrence for $f(n)$. The source notes that the principal part of a certificate recurrence might vanish in this construction, which it never observed, and that with a $\mathbf{k}$-free recurrence a homogeneous relation is always obtained.

## Depends on

- [Certificate recurrences from k-free recurrences](certificate-recurrence-from-k-free-recurrence.md)
- [Proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)

## Proof depends on

- [Certificate recurrences from recurrences whose coefficients carry the summation variables](certificate-recurrence-from-non-k-free-recurrence.md)
- [Sister Celine's recurrence theorem for definite hypergeometric sums](../wilf-zeilberger-creative-telescoping/sister-celine-definite-sum-recurrence.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Sections 3.3 and 3.4, Definition 3.4, Theorem 3.5 and Theorem 3.6 with the discussion of nonstandard boundary conditions.
