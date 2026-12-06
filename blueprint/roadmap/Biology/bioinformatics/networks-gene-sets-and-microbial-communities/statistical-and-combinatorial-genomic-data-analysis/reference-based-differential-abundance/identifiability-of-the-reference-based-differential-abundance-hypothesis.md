# Identifiability of the reference-based differential abundance hypothesis

Let $d \ge 0$ be a number of components, indexed by $[d] = \{1, \dots, d\}$, and let $Q_1 = (Q_{1,i})_{i \in [d]}$ and $Q_2 = (Q_{2,i})_{i \in [d]}$ be real vectors. A set $I \subseteq [d]$ is a *reference set* for $Q_1$ and $Q_2$ if there is a constant $b > 0$ with

$$
Q_{1,i}=b\,Q_{2,i}\qquad(i\in I).
$$

For a set $I \subseteq [d]$ and a component $i \in [d]$, the *reference-based null hypothesis* at $i$ relative to $I$ is

$$
H_{i,0}(I):\ \frac{Q_{1,i}}{\sum_{j\in I}Q_{1,j}}=\frac{Q_{2,i}}{\sum_{j\in I}Q_{2,j}},
$$

where a quotient whose denominator is $0$ is read as $0$.

**Proposition.**

1. Assume $Q_{1,i}+Q_{2,i}>0$ for every $i\in[d]$. Every reference set $I$ with $|I|>d/2$ has $\sum_{j\in I}Q_{1,j}>0$ and $\sum_{j\in I}Q_{2,j}>0$. Any two reference sets $I$ and $J$ with $|I|>d/2$ and $|J|>d/2$ give the same null hypotheses: for every component $i$, $H_{i,0}(I)$ holds if and only if $H_{i,0}(J)$ holds.
2. If $d \ge 2$, there are vectors $Q_1$ and $Q_2$ with $Q_{1,i} > 0$ and $Q_{2,i} > 0$ for every $i$ (so $Q_{1,i}+Q_{2,i}>0$), each summing to $1$, two nonempty reference sets $I$ and $J$ for them with $|I| \le d/2$ and $|J| \le d/2$, and a component $i$ at which $H_{i,0}(I)$ holds and $H_{i,0}(J)$ does not.

## Proof sketch

Under the positivity assumption, a component $j$ of a reference set with factor $b$ has $Q_{1,j}=bQ_{2,j}$ with $Q_{2,j}>0$, so the sums over a nonempty reference set are positive. Two reference sets of size more than $d/2$ intersect. A component $i$ in the intersection has $Q_{1,i}=bQ_{2,i}$ with $Q_{2,i}>0$, so it forces both sets to have the same scale factor $b$; relative to a nonempty reference set with factor $b$, the null hypothesis at a component $i$ holds exactly when $Q_{1,i}=bQ_{2,i}$, so both sets define the same null for every component. Without positivity the scale factor is not pinned down: for $d=3$, $Q_1=(0,\tfrac12,\tfrac12)$ and $Q_2=(0,\tfrac13,\tfrac23)$, both $\{1,2\}$ (with $b=\tfrac32$) and $\{1,3\}$ (with $b=\tfrac34$) are reference sets of size $2>d/2$, and they disagree on component $3$. For item 2, take two disjoint nonempty sets of at most $d/2$ components each, for example two single components, with $Q_1$ uniform and $Q_2$ proportional to $2$ on the first set and to $1$ elsewhere; each set is a reference set and declares the other differential. For $d \le 1$ a set of at most $d/2$ components is empty, its sums vanish, and every null hypothesis relative to it holds under the reading of a quotient by $0$, so no two such sets contradict each other.

## Remarks

The section and equation numbers in these remarks are those of the preprint version arXiv:2101.08765v3 (2022). In the source's setting, $A=(A_1,\dots,A_d)\ge0$ are the absolute abundances of $d$ components (for example taxa), observed only through multinomial counts $N\mid P,N^*\sim\mathrm{Multinomial}(N^*,P)$ with relative abundances $P_i=A_i/\sum_jA_j$ (Section 2.1, Eq. (1)). For two populations $\pi_1,\pi_2$ of abundance vectors, $Q_{k,i}=\mathbb E_{\pi_k}(P_i)$ is the expected relative abundance of component $i$ (Section 2.1, below Eq. (3)). The source defines a reference set by Eq. (4), so that ratios inside it do not change between the populations, and tests $H_{i,0}$ against the alternative $H_{i,1}$ that the two ratios differ, Eq. (5) (Section 2.2). Only $Q_1$ and $Q_2$ enter these definitions, so the statement takes them as any real vectors; the vectors of item 2 have positive entries summing to $1$, so they can be expected relative abundances.

The source states both claims as Proposition 1 (Section 2.2) without the assumption $Q_{1,i}+Q_{2,i}>0$, which it makes in Section 3.1, and without a condition on $d$; the example without positivity in the proof sketch shows that the first claim needs the assumption, and item 2 needs $d \ge 2$.

The hypothesis on absolute abundances, $\mathbb E_{\pi_1}A_i=\mathbb E_{\pi_2}A_i$ (Eq. (2)), cannot be tested consistently from compositions alone (Section 2.1, Example 1). The source calls the reference-based hypothesis roughly equivalent to it when expected absolute abundances inside a reference set $I$ are unchanged, $\mathbb E_{\pi_1}A_i=\mathbb E_{\pi_2}A_i$ for $i\in I$ (Section 2.2, Eq. (6)); the two need not agree exactly, since expected shares are not ratios of expected abundances.

## Sources

- Shulei Wang, "Robust differential abundance test in compositional data", *Biometrika* 110 (2023), 169–185, <https://doi.org/10.1093/biomet/asac029>. Preprint version: arXiv:2101.08765v3 (2022), Section 2 (model Eq. (1), reference set and reference-based hypothesis) and Proposition 1, and Section 3.1 (the assumption $Q_{1,i}+Q_{2,i}>0$), <https://doi.org/10.48550/arXiv.2101.08765>.
