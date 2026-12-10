# Random markets and regular sequences

A *random market* $\tilde\Gamma = (C, S, \succ_C, k, \mathcal D)$ consists of finite sets $C$ of colleges and $S$ of students, the colleges' lists, quotas and responsive preferences $\succ_C = (\succ_c)_{c \in C}$ of a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md), a positive integer $k \le |C|$, and a probability distribution $\mathcal D = (p_c)_{c \in C}$ on $C$ with every $p_c > 0$. It induces a market by drawing each student's preference list independently across students:

- step 1: draw a college from $\mathcal D$ and rank it first;
- step $t \le k$: draw colleges independently from $\mathcal D$ until one appears that was not drawn in steps $1, \dots, t-1$, and rank it $t$-th.

The student finds these $k$ colleges acceptable and every other college unacceptable. When $\mathcal D$ is uniform, the list is uniform over all lists of length $k$.

A sequence of random markets $(\tilde\Gamma^1, \tilde\Gamma^2, \dots)$ with $\tilde\Gamma^n = (C^n, S^n, \succ_{C^n}, k^n, \mathcal D^n)$ and $|C^n| = n$ is *regular* if there are positive integers $k$ and $\bar q$ such that, for all $n$:

1. $k^n = k$;
2. $q_c \le \bar q$ for every $c \in C^n$;
3. $|S^n| \le \bar q\, n$;
4. every student in $S^n$ is acceptable to every college in $C^n$.

The length of students' lists stays fixed, quotas stay bounded, the number of students grows at most linearly in the number of colleges, and college preferences are otherwise arbitrary. The source notes that condition 3 may use a bound other than $\bar q$; with a separate constant the definition here is unchanged in substance.

## Depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section II.A, the random market and Definition 2 with its footnote 21; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
