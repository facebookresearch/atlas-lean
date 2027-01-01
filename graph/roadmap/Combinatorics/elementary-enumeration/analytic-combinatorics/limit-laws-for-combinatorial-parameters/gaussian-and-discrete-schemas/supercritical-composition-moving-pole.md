# The pole of a supercritical composition moves analytically

Let $g$ and $h$ be power series with nonnegative real coefficients and radii of convergence $R_g,R_h>0$. Suppose $g$ extends meromorphically to $|w|<R$ for some $R>R_g$, its unique singularity of least modulus is the simple pole at $w=R_g$, $h(0)=0$, the radial limit of $h$ at $R_h$ is greater than $R_g$, and $h$ is aperiodic. There is a unique $a\in(0,R_h)$ with $h(a)=R_g$.

For $u$ in a sufficiently small complex neighbourhood of $1$, there is a unique solution $b(u)$ near $a$ of

$$u h(b(u))=R_g,\qquad b(1)=a,$$

and $b$ is analytic there. The function $z\mapsto F(z,u)=g(uh(z))$ has $b(u)$ as a simple pole and its unique dominant singularity. If

$$g(w)=\frac{c_g}{1-w/R_g}+O(1)\qquad(w\to R_g),$$

then, uniformly for $u$ in a fixed neighbourhood of $1$,

$$[z^n]F(z,u)=c(u)b(u)^{-n}\bigl(1+O(K^{-n})\bigr),\qquad c(u)=\frac{c_gR_g}{u b(u)h'(b(u))},$$

for some $K>1$ as $n\to\infty$.

## Depends on

- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)

## Proof depends on

- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)
- [Uniform extraction at a moving simple pole](uniform-coefficient-extraction-at-a-moving-simple-pole.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, the proof of Proposition IX.6, pp. 651–652, which proves each clause, including Eq. (34) and the uniform coefficient estimate; §IV.7.1, Lemma IV.2, p. 275; §IV.6.1, Lemma IV.1 and its equality case, pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf).
