# Seat lines and the threshold of an apportionment instance

Let $(p, H)$ be an apportionment instance with $n$ states. Its *seat lines* are the affine functions

$$\ell_{i,t}(\delta) = \frac{t + \delta}{p_i}, \qquad \delta \in [0, 1],$$

for $i \in \{1, \dots, n\}$ and $t \in \{0, \dots, H - 1\}$; they form a family $L(p, H)$ of $nH$ members indexed by $(i, t)$, in which two members coincide as functions when $p_i = p_j$. For $\delta \in [0, 1]$ the *threshold* is

$$\lambda_H(\delta) = \min\bigl\{\lambda \in \mathbb{R} : |\{(i, t) : \ell_{i,t}(\delta) \le \lambda\}| \ge H\bigr\},$$

the $H$-th smallest of the $nH$ values $\ell_{i,t}(\delta)$ counted with multiplicity. A seat line *meets* $\lambda_H$ if $\ell_{i,t}(\delta) = \lambda_H(\delta)$ for some $\delta \in [0, 1]$. A *vertex* of $\lambda_H$ is a point $\delta \in [0, 1]$ at which two seat lines that differ as functions both take the value $\lambda_H(\delta)$.

More generally, for a finite indexed family $F$ of affine functions on $[0, 1]$ and an integer $h$ with $1 \le h \le |F|$, $\lambda^F_h(\delta)$ is the $h$-th smallest of the values $\ell(\delta)$, $\ell \in F$, counted with multiplicity, and its vertices are defined in the same way; thus $\lambda_H = \lambda^{L(p, H)}_H$.

## Remarks

When the populations are pairwise distinct, the source identifies the graph of $\lambda_H$ with the $(H - 1)$-level of the arrangement of the seat lines: the closure of the edges of the arrangement that have exactly $H - 1$ lines strictly below them.

## Depends on

- [Stationary divisor methods and breaking points](stationary-divisor-methods-and-breaking-points.md)

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 3.2 (the family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line arrangement).
