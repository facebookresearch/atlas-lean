# The finite-rank bounded-transform path

With $f(x)=x(1+x^2)^{-1/2}$ and $0\le t\le1$,

$$f(D_t)=f(D_0)+\frac{t}{\sqrt{1+t^2}}V_K.$$

Consequently the bounded transforms form a norm-continuous path and differ from the initial one by finite-rank operators. In even data they are odd for $\Gamma_K$.

## Proof sketch

The two-copy kernel subspace reduces $D_t$, as does its orthogonal complement. On the latter $D_t=D_0$. On the former $D_0=0$, $D_t=tV_K$ and $V_K^2=I$, so odd spectral functional calculus gives the displayed coefficient. The coefficient is continuous in $t$; grading follows from the odd function and the repaired odd operator. No unbounded interval-module operator is used.

## Depends on

- [The canonical two-copy kernel operator](canonical-kernel-operator.md)

## Proof depends on

- [The domain and square of the kernel path](kernel-operator-square-domain.md)
- [Self-adjointness and invertibility of the canonical repair](kernel-operator-invertibility-and-grading.md)
- [The bounded measurable spectral star representation](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-borel-functional-calculus.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Canonical repair in section 6.1, pp.106–107; this is its explicit finite-kernel spectral calculation.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Bounded-transform convention in section 17.11, pp.164–165.
