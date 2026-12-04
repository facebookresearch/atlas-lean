# Principal primes with local congruence and sign conditions

Let $A=\mathcal O_F$ for a number field $F$, let $a,b\in A\setminus\{0\}$ with $aA+bA=A$, and let $T$ be a finite set of finite primes disjoint from $b$. For each $P\in T$, choose an open subgroup $V_P\subseteq\mathcal O_{F_P}^\times$ and $x_P\in F_P^\times$ with $n_P=\operatorname{ord}_P(x_P)\ge0$. Then infinitely many primes $Q\notin T$ admit $c\in A$ with $c\equiv a\pmod{bA}$, $c\in x_PV_P$ at $T$, $c$ positive at every real place, and $cA=Q\prod_{P\in T}P^{n_P}$.

## Proof sketch

Build an idele $y$ equal to $a$ at primes dividing $b$, to $x_P$ at $T$ and to1 elsewhere. Let $V$ be the adelic congruence product above. Prime-idele density chooses $r$ at a prime $Q$ outside $T$ and $b$ with $[r]\in[y]^{-1}\operatorname{im}(V)$. Thus $yrv$ is a principal idele $c$ for some $v\in V$. Its local components give the congruence, prescribed cosets and positivity. The finite-idele ideal map yields $cA=Q\prod P^{n_P}$; this integral ideal contains $c$, so $c\in A$.

## Depends on

- [Topological idele group](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-group.md)

## Proof depends on

- [Adelic congruence products have finite-index image in idele classes](adelic-congruence-product-finite-index.md)
- [Prime idele classes occur in every finite-index open coset](prime-idele-density-in-finite-index-cosets.md)
- [A principal idele gives the principal fractional ideal](principal-idele-ideal-compatibility.md)
- [Finite ideles modulo integral units give fractional ideals](finite-idele-ideal-exactness.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.10), printed pp.83–84, narrowed to O_F with positive real/whole complex factors; every local finite subgroup is only required open inside integral units.
