# Plücker relation for interior and left endpoint Wronskians

Let $I=(a,b)$ with $-\infty\le a<b\le+\infty$. Suppose $1/p,q,r$ are real and
locally integrable on $I$, with $1/p$ and $r$ positive almost everywhere.
Write $f^{[1]}=pf'$ and $\tau f=(-(f^{[1]})'+qf)/r$, with derivatives taken
almost everywhere.

Take $f_1,f_2,f_3,f_4$ in the maximal domain $D(\tau)$: for each
$i\in\{1,2,3,4\}$ the complex functions $f_i$ and $f_i^{[1]}$ have locally
absolutely continuous representatives, and $f_i,\tau f_i\in L^2(I,r\,dx)$.
For $i,j\in\{1,2,3,4\}$ use these representatives without conjugation and set

$$
[ij]_x=W_x(f_i,f_j)=f_i(x)f_j^{[1]}(x)-f_i^{[1]}(x)f_j(x)\qquad(x\in I).
$$

At the left endpoint put $[ij]_a=W_a(f_i,f_j)=\lim_{x\downarrow a}[ij]_x$,
where the limit is taken inside $I$ and means $x\to-\infty$ if $a=-\infty$.
No separate endpoint values of $f_i$ or $f_i^{[1]}$ are required.

The relation attributed to Teschl states that for every $t\in I\cup\{a\}$,

$$
[12]_t[34]_t+[13]_t[42]_t+[14]_t[23]_t=0.
$$

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Maximal domain of the Sturm–Liouville expression](maximal-domain-in-the-weighted-square-integrable-space.md)
- [Modified Wronskian in quasi-derivatives](modified-wronskian-in-quasi-derivatives.md)
- [Endpoint Wronskians on the maximal domain](endpoint-wronskians-on-the-maximal-domain.md)

## Proof depends on

- [Plücker identity for four pairs of boundary data](plucker-identity-for-four-pairs.md)
- [Lagrange identity at the endpoints](lagrange-identity-at-the-endpoints.md)
- [Uniqueness of a Hausdorff limit](../../../../sequences-and-series/limits-of-real-sequences/unique-limit.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://doi.org/10.1090/gsm/157), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, p. 222, (9.17) and the endpoint-limit assertion in the proof of Lemma 9.5.
