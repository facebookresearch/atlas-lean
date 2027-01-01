# Logarithmic decomposition of a harmonic function on a punctured disc

**Lemma (Lebl, proof of Theorem 7.3.2).** Let $p\in\mathbb C$, let $r>0$, and let $f$ be real-valued and harmonic on $D^*=\{z\in\mathbb C:0<|z-p|<r\}$. The derivatives of local holomorphic functions with real part $f$ agree on overlaps and define one holomorphic function $\varphi$ on $D^*$. If $a$ is the coefficient of $(z-p)^{-1}$ in the Laurent expansion of $\varphi$, then $a$ is real and there is a holomorphic function $\psi$ on $D^*$ such that

$$f(z)=a\log|z-p|+\operatorname{Re}\psi(z)\qquad(z\in D^*).$$

This does not require $f$ to be nonnegative and does not assert that $\psi$ extends across $p$.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../exists-differentiable-on-re-eq-of-harmon.md)
- [A holomorphic primitive for the nonresidue Laurent terms](primitive-of-nonresidue-laurent-terms.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof

On each connected overlap, two local holomorphic functions with real part $f$ differ by a constant, so their derivatives agree. Integrating the nonresidue Laurent terms gives a single-valued holomorphic function $P$ on $D^*$ with $P'(z)=\varphi(z)-a/(z-p)$. Thus a local holomorphic function with real part $f$ is $P+aL$ up to an additive constant, where $L$ is a local branch of the logarithm of $z-p$.

On continuing this expression once around a positively oriented circle centered at $p$, $P$ returns to its initial value and $L$ increases by $2\pi i$. The real part must return to the initial value of $f$, so $\operatorname{Re}(2\pi i a)=-2\pi\operatorname{Im}a=0$. Since $a$ is real, $f-\operatorname{Re}P-a\log|z-p|$ is locally constant, hence constant on the connected punctured disc. Adding that real constant to $P$ gives $\psi$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §7.3.1, proof of Theorem 7.3.2, pp. 184–185](https://www.jirka.org/ca/ca.pdf#page=184), through the logarithmic decomposition before nonnegativity is used. [§4.5.1, Lemma 4.5.3, p. 110](https://www.jirka.org/ca/ca.pdf#page=110) gives the change in the continued argument along a path.
