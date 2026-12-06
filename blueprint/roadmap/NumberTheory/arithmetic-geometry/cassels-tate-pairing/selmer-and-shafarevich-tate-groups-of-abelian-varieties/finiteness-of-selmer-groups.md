# Finiteness of the Selmer groups

Let $K$, $A$, $S$ and $m$ be as in
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md): $S$ contains the
archimedean places and the places of bad reduction of $A$, and $m \ge 1$ is a unit in $R_{K,S}$.

1. If $S$ is finite, the groups $S_S(K, A)_m$ and $\text{Ш}_S(K, A)[m]$ are finite.
2. For every integer $m \ge 1$, the $m$-Selmer group $S^{(m)}(K, A)$ and $\text{Ш}(K, A)[m]$ are finite.
3. For every integer $m \ge 1$, $S(K, A, m)$ and $\text{Ш}(K, A)(m)$ are extensions of finite groups by divisible groups
   isomorphic to direct sums of copies of $\mathbb{Q}_\ell/\mathbb{Z}_\ell$ for primes $\ell$ dividing $m$: each has such a
   divisible subgroup with finite quotient.
4. In particular, for every prime $\ell$, $\text{Ш}(K, A)(\ell)$ has a divisible subgroup isomorphic to a direct sum of copies
   of $\mathbb{Q}_\ell/\mathbb{Z}_\ell$, with finite quotient.

Proof (Milne). For 1, $H^1(G_S, A_m)$ is finite when $S$ is finite, hence so is its subgroup $S_S(K, A)_m$, and so is
$\text{Ш}_S(K, A)[m]$ by the Selmer sequence. For 2, choose a finite $S$ containing the archimedean places, the places of bad
reduction of $A$ and the places above the primes dividing $m$, so that $m$ is a unit in $R_{K,S}$; taking the elements killed
by $m$ in the first equality of the independence of $S$ gives $\text{Ш}(K, A)[m] = \text{Ш}_S(K, A)[m]$, which is finite by 1.
In the Selmer exact sequence for the set of all places, $0 \to A(K)/mA(K) \to S^{(m)}(K, A) \to \text{Ш}(K, A)[m] \to 0$, the
quotient $\text{Ш}(K, A)[m]$ is therefore finite, and the kernel $A(K)/mA(K)$ is finite by the weak Mordell–Weil theorem; so
$S^{(m)}(K, A)$, an extension of a finite group by a finite group, is finite. Then
3 follows, as Milne says, from the finiteness of the groups killed by $m$ in these torsion groups, and 4 is 3 for
$m = \ell$. Moreover, the number $r$ of copies in 4 is finite, because the $\ell$-torsion of a direct sum of $r$ copies of
$\mathbb{Q}_\ell/\mathbb{Z}_\ell$ has order $\ell^r$ and lies in the finite group $\text{Ш}(K, A)[\ell]$; and a divisible subgroup $D$
of finite index lies in the maximal divisible subgroup $M$, and $M/D$ is divisible and finite, hence zero, so $M = D$ and the
quotient of $\text{Ш}(K, A)(\ell)$ by its maximal divisible subgroup is finite.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md)

## Proof depends on

- [Finiteness and cohomological dimension of Galois groups with restricted ramification](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/finiteness-and-cohomological-dimension-of-g-s.md), for the finiteness of $H^1(G_S, A_m)$ for finite $S$ (its item 2)
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for $A_m \subseteq A(K_S)$
- [The Selmer exact sequence](selmer-exact-sequence.md)
- [The m-primary Shafarevich–Tate and Selmer groups do not depend on S](shafarevich-tate-group-does-not-depend-on-s.md)
- [The weak Mordell–Weil theorem](weak-mordell-weil-theorem.md), for the finiteness of $A(K)/mA(K)$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Remark 6.7, p. 77 ("Therefore its subgroup $S_S(K, A)_m$ is finite when $S$ is finite, and (6.4) then shows
  that $\text{Ш}_S(K, A)_m$ is finite. It follows now from (6.6) that $\text{Ш}(K, A)_m$ is finite, and (6.4) in turn shows that
  $S(K, A)_m$ is finite. Consequently, $S(K, A)(m)$ and $\text{Ш}(K, A)(m)$ are extensions of finite groups by divisible groups
  isomorphic to direct sums of copies of $\mathbb{Q}_\ell/\mathbb{Z}_\ell$, $\ell$ dividing $m$"), and his (4.15) for the
  finiteness of $H^1(G_S, A_m(K_S))$; Proposition 6.2, p. 74, for the finiteness of $A(K)/mA(K)$ in the Selmer sequence
  (Proposition 6.4, p. 75).
