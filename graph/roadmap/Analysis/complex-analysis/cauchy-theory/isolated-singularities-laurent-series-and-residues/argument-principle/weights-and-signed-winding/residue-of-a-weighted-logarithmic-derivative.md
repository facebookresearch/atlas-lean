# Residue of a holomorphically weighted logarithmic derivative

Let $a$ be a zero or a pole of a meromorphic function $f$ of finite signed order $m$: on a punctured neighborhood, $f(z)=(z-a)^m F(z)$, where $F$ is holomorphic near $a$ and $F(a)\ne0$. Thus $m$ is positive for a zero and negative for a pole. If $h$ is holomorphic near $a$, then

$$\operatorname{Res}_{z=a}\left(h(z)\frac{f'(z)}{f(z)}\right)=m\,h(a).$$

The singular part is $m h(a)/(z-a)$; it may vanish when $h(a)=0$.

Indeed, taking the logarithmic derivative of $f(z)=(z-a)^mF(z)$ gives, for $z\ne a$ near $a$,

$$h(z)\frac{f'(z)}{f(z)}=\frac{m\,h(a)}{z-a}+m\,\frac{h(z)-h(a)}{z-a}+h(z)\frac{F'(z)}{F(z)}.$$

The second term extends holomorphically to $a$, with the value $m\,h'(a)$, and so does the third, because $F$ has no zero near $a$. If $h(a)=0$, the first term is zero and the singularity is removable.

In several variables this is used on a slice: let $f$ now be holomorphic near $(z'_0,a)$ in $\mathbb C^n\times\mathbb C$, and let the slice $g(w)=f(z'_0,w)$ have a zero of multiplicity $r\ge1$ at $a$. Then $h g'/g$ has at most a simple pole at $a$, with residue $r\,h(a)$.

## Depends on

- [Holomorphic function](../../../cauchy-riemann-equations/holomorphic-function.md)
- [Residue of a function at a point](../../residue-theorem/residue.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)

## Proof depends on

- [Residue sub inv](../../residues/residue-sub-inv.md): the simple reciprocal has residue one.
- [The residue is additive](../../residues/residue-add.md): split off the simple reciprocal term from its holomorphic remainder.
- [Residue const mul](../../residues/residue-const-mul.md): multiply by the signed order and the value of the weight.
- [Residue eq zero of eventually differentiable At](../../residues/residue-eq-zero-of-eventually-differenti.md): the remaining terms in the local expansion have zero residue.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.4, proof of Theorem 5.4.1, p. 137, especially the expansions after translating the zero or pole to the origin; Lemma 5.1.1, p. 122, and Corollary 5.2.3, p. 126.
