# An explicit contraction of a generator pair

The pair $P_m$ has a rational linear map $h$ of degree $-1$ with $dh+hd=\mathrm{id}-\eta\epsilon$. For even $m$ take

$$
h(u^r)=0,\qquad h(u^rv)=\frac{u^{r+1}}{r+1}\quad(r\geq0).
$$

For odd $m$ take $h(1)=0$, $h(uv^r)=0$ for $r\geq0$, and $h(v^r)=uv^{r-1}$ for $r\geq1$. In each case $h$ preserves the augmentation ideal and contracts it. The formula includes $m=0$.

## Proof sketch

For even $m$, $d(u^r)=r u^{r-1}v$ and $d(u^rv)=0$. Thus the two composites give the identity on every nonconstant monomial and vanish on $1$. For odd $m$, $d(uv^r)=v^{r+1}$ and $d(v^r)=0$, giving the same identity. These monomials form a basis; linear extension proves the equation. The factors $r+1$ are invertible over $\mathbb Q$. No topological interval or chain grading is used.

## Depends on

- [A contractible pair of free generators](contractible-generator-pair.md)
- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §1, contracting homotopies/Proposition 1.1 p277; Theorem 2.2/Proposition 2.3 pp282–283; Proposition 3.2 pp283–284.
