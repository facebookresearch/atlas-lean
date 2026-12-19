# Length division for primitive cycles and the length mark at one

Let $H\in tR[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class $X$ with no size-zero objects, and let $w$ be a further indeterminate recording the number of components, so that weighted series lie in $R[w][[t]]$. For $F\in R[w][[t]]$ write $F_r$ for the simultaneous scaling $t\mapsto t^r$, $u_i\mapsto u_i^r$, $w\mapsto w^r$.

A cycle is primitive when all of its linear representations are primitive. A primitive cycle of $\ell$ components has exactly $\ell$ linear representations, all distinct and all primitive, and every primitive list of $\ell$ components represents exactly one primitive cycle. So the weighted series $PC$ of the primitive cycles is obtained from the weighted series $PS$ of the [primitive lists](weighted-moebius-inversion.md) by dividing the coefficient of $w^\ell$ by $\ell$ for every $\ell\ge1$, which gives

$$PC = \sum_{r\ge1}\frac{\mu(r)}{r}\Bigl[-\log\bigl(1-w^rH_r\bigr)\Bigr].$$

Here $-\log(1-Z)$ means $\sum_{j\ge1}Z^j/j$ for $Z$ with zero constant coefficient: dividing the coefficient of $w^{jr}$ in $\mu(r)(w^rH_r)^j$ by $jr$ produces exactly these terms. Setting $w=1$ afterwards forgets the number of components and leaves a series in $R[[t]]$.

## Depends on

- [Möbius inversion for simultaneous size, mark and length scaling](weighted-moebius-inversion.md)
- [Primitive words](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Primitivity via distinct rotations](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730](https://ac.cs.princeton.edu/home/AC.pdf): "A cycle is primitive if all of its linear representations are primitive. There is an exact one-to-$\ell$ correspondence between primitive $\ell$–cycles and primitive $\ell$–sequences. Thus, the BGF $PC(z,u)$ of primitive cycles is obtained by effecting the transformation $u^\ell\mapsto\frac1\ell u^\ell$ on $PS(z,u)$", with the term-wise integration that follows it, there with one mark.
