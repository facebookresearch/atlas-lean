# Differential forms on microcubes

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$D\subseteq R$ its first-order infinitesimals.
Let $M$ be an object and $V$ an object on which $(R,\cdot)$ acts. An **$n$-microcube** (or
$n$-tangent) on $M$ is a map $\gamma:D^n\to M$. A **differential $n$-form** on $M$ with values in $V$,
in the microcube sense, is a map $\omega:M^{D^n}\to V$ such that

- $\omega(\lambda_i\gamma)=\lambda\cdot\omega(\gamma)$ for every $\gamma\in M^{D^n}$, $\lambda\in R$ and
  $i=1,\dots,n$, where $(\lambda_i\gamma)(d_1,\dots,d_n)=\gamma(d_1,\dots,\lambda d_i,\dots,d_n)$; and
- $\omega(\gamma\circ D^\sigma)=\mathrm{sign}(\sigma)\,\omega(\gamma)$ for every permutation $\sigma$ of
  $\{1,\dots,n\}$, where $D^\sigma:D^n\to D^n$ permutes the coordinates by $\sigma$.

Write $E^n(M,V)$ for the object of such forms.

## Depends on

- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, (14.3), Definition 14.2 and (14.4)–(14.5). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
