# Canonical-database criterion for containment of conjunctive queries with arithmetic comparisons

Let $Q_1(\bar x_1)$ and $Q_2(\bar x_2)$ be safe [conjunctive queries with arithmetic comparisons](conjunctive-queries-with-arithmetic-comparisons.md) of the same head arity over $(\mathbb{Q}, <)$. Let $C$ be the finite set of all rational constants occurring in $Q_1$ or $Q_2$, and let $T$ be the union of $C$ with the set of variables of $Q_1$. Let $\mathcal{P}(Q_1, Q_2)$ be the set of all total preorders $\preceq$ on $T$ (with induced equivalence relation $u \sim v$ when $u \preceq v$ and $v \preceq u$, and strict order $u \prec v$ when $u \preceq v$ and not $v \preceq u$) that agree with the rational order on $C$ (for all $c, c' \in C$, $c \prec c'$ if and only if $c < c'$ in $\mathbb{Q}$, and $c \sim c'$ if and only if $c = c'$) and satisfy every arithmetic comparison atom $t \mathrel{\theta} t'$ of $Q_1$ (interpreting $=$, $\ne$, $<$, $\le$ as equivalence, non-equivalence, $\prec$, $\preceq$).

For each $\preceq \in \mathcal{P}(Q_1, Q_2)$, let $\rho_\preceq : T \to \mathbb{Q}$ be any map that fixes every constant in $C$ and satisfies $\rho_\preceq(u) < \rho_\preceq(v) \iff u \prec v$ and $\rho_\preceq(u) = \rho_\preceq(v) \iff u \sim v$ for all $u, v \in T$ (such a map exists because $(\mathbb{Q}, <)$ is dense without endpoints), and let $D_\preceq$ be the canonical database consisting of the ground facts $R(\rho_\preceq(\bar u))$ for the relational atoms $R(\bar u)$ of $Q_1$. Then $Q_1 \subseteq Q_2$ if and only if $\rho_\preceq(\bar x_1) \in Q_2(D_\preceq)$ for every $\preceq \in \mathcal{P}(Q_1, Q_2)$.

Equivalently, $Q_1 \subseteq Q_2$ holds if and only if for every $\preceq \in \mathcal{P}(Q_1, Q_2)$ there is a map $h$ from the variables and constants of $Q_2$ to the equivalence classes $T / {\sim}$ that maps each constant $c$ of $Q_2$ to $[c]_\sim$, maps the head tuple $\bar x_2$ to $[\bar x_1]_\sim$, maps each relational atom of $Q_2$ to the $\sim$-image of a relational atom of $Q_1$, and satisfies $h(t) \mathrel{\theta} h(t')$ in the quotient linear order $(T / {\sim}, \prec)$ for every arithmetic comparison atom $t \mathrel{\theta} t'$ of $Q_2$.

## Depends on

- [Conjunctive queries with arithmetic comparisons](conjunctive-queries-with-arithmetic-comparisons.md)

## Proof depends on

- [Answers of a conjunctive query](answers-of-a-conjunctive-query.md)

## Sources

- F. Afrati, C. Li and P. Mitra, "Rewriting queries using views in the presence of arithmetic comparisons", *Theoretical Computer Science* 368(1-2), 2006, pp. 88-123, <https://doi.org/10.1016/j.tcs.2006.08.020> (author PDF at <https://ics.uci.edu/~chenli/pub/2006-alm.pdf>), Section 2.2 (author PDF p. 7).
- A. Klug, "On conjunctive queries containing inequalities", Computer Sciences Technical Report #477, University of Wisconsin-Madison, May 1982, <https://research.cs.wisc.edu/techreports/1982/TR477.pdf>, Section 3, Lemmas 1-3 and Theorem 1 (pp. 10-13, stated for $\{=, <, \le\}$ and the constants of $Q_1$; published in *Journal of the ACM* 35(1), 1988, pp. 146-160 (not read; unverified)).
- R. van der Meyden, "The complexity of querying indefinite data about linearly ordered domains", author's final manuscript (13 May 1996, <http://www.cse.unsw.edu.au/~meyden/research/jcss-final.ps>; published in *Journal of Computer and System Sciences* 54(1), 1997, pp. 113-135, <https://doi.org/10.1006/jcss.1997.1455>), Section 2, Proposition 2.8, Corollary 2.9 and Proposition 2.10 (manuscript pp. 16-18, for constant-free queries).
