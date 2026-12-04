# Feller semigroups on a compact space

Let $K$ be a compact metric space. A Feller semigroup on the real Banach
space $C(K,\mathbb R)$, with its supremum norm, is a strongly continuous
contraction semigroup $(T(t))_{t\ge 0}$ of positive operators such that

$$
 T(t)\mathbf 1=\mathbf 1\qquad(t\ge 0),
$$

where $\mathbf 1$ is the constant function with value $1$.

## Construction

Positivity means that $f(x)\ge 0$ for every $x\in K$ implies
$(T(t)f)(x)\ge 0$ for every $x\in K$. The semigroup laws are $T(0)=I$ and
$T(s+t)=T(s)T(t)$. Strong continuity is norm continuity of
$t\mapsto T(t)f$ for every $f\in C(K,\mathbb R)$, and contractivity means
$\|T(t)\|\le 1$ for every $t\ge 0$.

## Depends on

- [Strongly continuous operator semigroups](strongly-continuous-semigroup.md)

## Sources

- Günter Lumer and Ralph S. Phillips, Dissipative operators in a Banach space, Pacific Journal of Mathematics 11 (1961), 679–698, DOI 10.2140/pjm.1961.11.679 — [checked edition](https://msp.org/pjm/1961/11-2/pjm-v11-n2-p19-s.pdf), §3 discussion of contraction generators on C of a compact Hausdorff space and constant functions, printed p. 688.
