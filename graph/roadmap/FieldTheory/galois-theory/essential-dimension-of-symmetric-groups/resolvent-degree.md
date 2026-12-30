# Resolvent degree

Let $k$ be a field of characteristic $0$. A *rational cover* is a rational map $Y \dashrightarrow X$ of irreducible varieties over $k$ that is dominant and generically finite.

The *essential dimension* $\operatorname{ed}_k(Y \dashrightarrow X)$ of a rational cover is the least $d$ such that the cover is a rational pullback of a rational cover of varieties of dimension $d$: there are a rational cover $\widetilde{W} \dashrightarrow W$ with $\dim W = d$, a Zariski open subset $U \subseteq X$ and a morphism $f \colon U \to W$ such that the pullback $f^* \widetilde{W}$ is isomorphic to $Y|_U$ over $U$.

The *resolvent degree* $\operatorname{RD}_k(Y \dashrightarrow X)$ is the least $d$ for which there is a tower of rational covers

$$X_r \dashrightarrow X_{r-1} \dashrightarrow \cdots \dashrightarrow X_1 \dashrightarrow X_0 = X$$

with $\operatorname{ed}_k(X_i \dashrightarrow X_{i-1}) \le d$ for every $i$, together with a dominant rational map $X_r \dashrightarrow Y$ over $X$.

For $n \ge 1$ let $\mathcal{P}_n \cong \mathbb{C}^n$ be the space of monic complex polynomials of degree $n$ and let $\widetilde{\mathcal{P}}_n = \{(P, \lambda) : P(\lambda) = 0\} \subseteq \mathcal{P}_n \times \mathbb{C}$ be its root cover, an $n$-sheeted cover of $\mathcal{P}_n$ branched along the polynomials with a repeated root. The number $\operatorname{RD}(n) = \operatorname{RD}_{\mathbb{C}}(\widetilde{\mathcal{P}}_n \to \mathcal{P}_n)$ is the least number of parameters to which the problem of finding a root of the general polynomial of degree $n$ can be reduced.

## Expansion

This page is still to be broken down. A good expansion has definition pages for rational covers, for the pullback of a rational cover and for the essential dimension of a cover, and then states resolvent degree on a page of its own with those as prerequisites. Brauer's field-theoretic definition, for a finite extension of fields, is equivalent and may be the form to state first; it compares with the [essential dimension of the symmetric group](ed-sn.md), which allows no auxiliary irrationalities and is therefore at least as large. The classical upper bounds are results and belong on pages of their own. A formula in radicals is a tower in which every step is a pullback of a cover $z \mapsto z^d$ of the line, so the root cover of a family of polynomials that is solvable by radicals has resolvent degree at most $1$; this gives $\operatorname{RD}(n) = 1$ for $2 \le n \le 4$. Bring's reduction of the quintic to a family with one parameter gives $\operatorname{RD}(5) = 1$. The reduction of Bring and Hamilton, which is Theorem 7.2 of Farb and Wolfson, gives $\operatorname{RD}(n) \le n - 4$ for every $n \ge 5$.

## Sources

- B. Farb and J. Wolfson, *Resolvent degree, Hilbert's 13th Problem and geometry*, Enseign. Math. 65 (2019), 303–376: Definition 1.2 (rational cover), Definition 1.3 (essential dimension and resolvent degree of a cover), the remarks before it on formulas in radicals and on Bring's reduction, and Theorem 7.2 for the bound of Bring and Hamilton; Section 2.1 for the equivalence with Brauer's definition (numbering read in arXiv:1803.04063v2).
- R. Brauer, *On the resolvent problem*, Ann. Mat. Pura Appl. (4) 102 (1975), 45–55.
