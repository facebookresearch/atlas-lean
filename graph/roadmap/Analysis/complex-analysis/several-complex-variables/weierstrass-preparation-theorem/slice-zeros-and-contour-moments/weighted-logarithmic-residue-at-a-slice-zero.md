# Weighted logarithmic residue at a slice zero

**Lemma (Lebl, Appendix B, Theorem B.25, p. 212).** Let $f$ be holomorphic near $(z'_0,a)$ in $\mathbb C^n\times\mathbb C$, and let the slice $g(w)=f(z'_0,w)$ have a zero of multiplicity $r\ge 1$ at $a$. For any function $h$ holomorphic near $a$, the weighted logarithmic derivative $h(w)g'(w)/g(w)$ has at most a simple pole at $a$, with residue $r h(a)$. In particular, the singularity is removable if $h(a)=0$.

The local factorization $g(w)=(w-a)^r u(w)$, with $u$ holomorphic and $u(a)\ne 0$, gives

$$
h(w)\frac{g'(w)}{g(w)}=\frac{r h(a)}{w-a}+r\frac{h(w)-h(a)}{w-a}+h(w)\frac{u'(w)}{u(w)}.
$$

The last two terms extend holomorphically across $a$, leaving only the displayed simple principal part.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md): the computation is at one zero of the fixed slice, and $r$ is its multiplicity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §6.2, p. 169](https://www.jirka.org/scv/scv.pdf#page=169), gives the one-variable factorization at a zero; [Appendix B, Theorem B.25, p. 212](https://www.jirka.org/scv/scv.pdf#page=212), gives the weighted residue calculation.
