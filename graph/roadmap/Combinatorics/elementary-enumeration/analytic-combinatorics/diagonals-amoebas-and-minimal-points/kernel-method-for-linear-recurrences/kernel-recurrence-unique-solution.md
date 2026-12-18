# Unique solvability of a recurrence with a separated shift set

Let $d\ge1$, let $E\subset\mathbb Z^d$ be finite with constants $(c_s)_{s\in E}$ in $\mathbb C$, and suppose that the convex hull of $E$ in $\mathbb R^d$ contains no point of the closed nonpositive orthant $\{\boldsymbol x\in\mathbb R^d:x_j\le0\text{ for all }j\}$. In particular $\boldsymbol 0\notin E$, and $E$ may be empty.

Then for every downward-closed boundary set $B\subseteq\mathbb N^d$ and all boundary values $(b_{\boldsymbol r})_{\boldsymbol r\in B}$, the [boundary-value problem](kernel-boundary-value-problem.md) $(E,c,B,b)$ has exactly one solution $(a_{\boldsymbol r})_{\boldsymbol r\in\mathbb N^d}$: there is exactly one array with $a_{\boldsymbol r}=b_{\boldsymbol r}$ on $B$ and $a_{\boldsymbol r}=\sum_{\boldsymbol s\in E}c_{\boldsymbol s}a_{\boldsymbol r-\boldsymbol s}$ for every $\boldsymbol r\in Z=\mathbb N^d\setminus B$, where $a_{\boldsymbol t}=0$ whenever $\boldsymbol t$ has a negative coordinate.

## Depends on

- [Boundary-value problem for a constant-coefficient recurrence](kernel-boundary-value-problem.md)

## Proof depends on

- [Strict separation of a point from a closed convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, the well-foundedness criterion announced after (2.4) for shift sets in $\mathbb Z^d$, printed p. 48; Lemma 2.16 (existence and uniqueness of the values) and the first two paragraphs of its proof, printed pp. 51–52. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
