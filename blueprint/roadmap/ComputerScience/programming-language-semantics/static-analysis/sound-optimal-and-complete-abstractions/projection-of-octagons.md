# Projection of octagons

Let $m^+$ be a coherent DBM whose octagon is nonempty, over $\mathbb{I} = \mathbb{Q}$ or $\mathbb{R}$, with [strong closure](strong-closure-fixes-the-strongly-closed-dbms.md) $(m^+)^\bullet$, in the notation of [difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md). For each variable $v_i$,

$$\{t \mid \exists (s_0, \dots, s_{N-1}) \in D^+(m^+).\ s_i = t\} = \bigl[-(m^+)^\bullet_{2i\,2i+1}/2,\ (m^+)^\bullet_{2i+1\,2i}/2\bigr],$$

where a bound is included exactly when it is finite.

**Proof idea.** Every point of the octagon satisfies the two bounds, which are constraints of $(m^+)^\bullet$. By the saturation property of the strong closure each finite bound is attained by a point of the octagon, and the octagon is convex.

## Depends on

- [Strong closure fixes the strongly closed DBMs](strong-closure-fixes-the-strongly-closed-dbms.md)
- [Saturation of the octagon strong closure](saturation-of-the-octagon-strong-closure.md)
- [Strong closure gives the least octagon DBM](strong-closure-gives-the-least-octagon-dbm.md)
- [Octagon inclusion and equality by strong closure](octagon-inclusion-and-equality-by-strong-closure.md)
- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)

## Sources

- A. Miné, "The octagon abstract domain", *Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001)*, IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836, author copy <https://arxiv.org/abs/cs/0703084>, Section VI.B, Theorem 6.
