# Completed product for Goldfeld's condition (C3) from a weight-two newform

Let $f$ be a normalized newform of weight $2$ and level $N$ with sign $\varepsilon(f)$, let $K$ be an imaginary
quadratic field of discriminant $-d$, $d > 4$, with $d$ prime to $N$ and $\chi = \left(\frac{-d}{\cdot}\right)$ such that
$\chi(-N) = 1$, let $\lambda$ be the completely multiplicative function with $\lambda(p) = -1$, and put
$M = N/(4\pi^2)$, $\gamma(s) = M^s \Gamma(s)^2$,

$$\Psi(s) = L(f, s) L(f \otimes \lambda, s), \qquad G(s) = \frac{L(f \otimes \chi, s)}{L(f \otimes \lambda, s)}.$$

Then $d^s \gamma(s) \Psi(s) G(s) = \Lambda(f, s) \Lambda(f \otimes \chi, s)$, where $\Lambda(g, s) = Q^{s/2} (2\pi)^{-s} \Gamma(s) L(g, s)$ for a
normalized newform $g$ of level $Q$. Consequently, if $L(f, s)$ has a zero of order at least $3$ at $s = 1$, the
function $d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function on $\mathbb{C}$, of rapid decay at infinity in
vertical strips, invariant under $s \mapsto 2 - s$, with a zero of order at least $3$ at $s = 1$: condition (C3)
of Oesterlé's form of Goldfeld's criterion.

The identity: $\Psi G = L(f, s) L(f \otimes \chi, s)$, the level of $f \otimes \chi$ is $N d^2$ by the
[twist](../quadratic-twist-of-newform.md), and $N^{s/2} (N d^2)^{s/2} (2\pi)^{-2s} = d^s (N / 4\pi^2)^s = d^s M^s$. By the
[functional equation](weight-two-newform-euler-product-and-sign.md) of $\Lambda(f, s)$ and of $\Lambda(f \otimes \chi, s)$, both
entire and of rapid decay in vertical strips, the product is entire, of rapid decay, and satisfies
$\Lambda(f, 2 - s) \Lambda(f \otimes \chi, 2 - s) = \varepsilon(f) \varepsilon(f \otimes \chi) \Lambda(f, s) \Lambda(f \otimes \chi, s)$, with
$\varepsilon(f \otimes \chi) = \chi(-N) \varepsilon(f) = \varepsilon(f)$, so that the sign is $\varepsilon(f)^2 = 1$. The zero of order at least $3$
of $L(f, s)$ at $s = 1$ is one of $\Lambda(f, s)$, as $N^{s/2} (2\pi)^{-s} \Gamma(s)$ does not vanish at $1$, and
$\Lambda(f \otimes \chi, s)$ is entire.

## Depends on

- [Twists of weight-two newforms by quadratic characters](../quadratic-twist-of-newform.md), for $f \otimes \chi$ and $\varepsilon(f \otimes \chi)$
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$

## Proof depends on

- [Euler product and functional equation of a weight-two newform](weight-two-newform-euler-product-and-sign.md), for the continuation, rapid decay and functional equation of $\Lambda(f, s)$ and $\Lambda(f \otimes \chi, s)$
- [Twists of weight-two newforms by quadratic characters](../quadratic-twist-of-newform.md), for the level $N d^2$ and the sign $\chi(-N) \varepsilon(f)$ of $f \otimes \chi$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C3) of §3 and §4.1, Proposition 2 and its proof (the sign of the functional equation is $+1$ because $\chi(-N) = 1$, §2.2), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
