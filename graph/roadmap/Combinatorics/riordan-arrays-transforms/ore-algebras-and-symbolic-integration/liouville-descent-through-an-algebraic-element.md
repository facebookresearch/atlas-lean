# A Liouville representation descends through an algebraic element

Let $(F,D)$ be a differential field of characteristic $0$ and $F(t)$ a differential extension field of $F$ in which $t$ is algebraic over $F$. If an element $a\in F$ has a representation $a=\sum_{i=1}^{n} c_i\,Du_i/u_i+Dv$ with $n\ge0$, constants $c_i\in C_F$, nonzero $u_i\in F(t)$ and $v\in F(t)$, then $a$ has such a representation with all $u_i$ and $v$ in $F$: $a=\sum_{i=1}^{n} (c_i/[K:F])\,Dw_i/w_i+Dy$ with nonzero $w_i\in F$ and $y\in F$. Here $K$ is the smallest normal algebraic extension field of $F$ that contains $F(t)$, with the unique derivation that extends $D$, $[K:F]$ is its degree over $F$, and the elements are $w_i=\prod_\sigma\sigma(u_i)$ and $y=\sum_\sigma\sigma(v)/[K:F]$ over the automorphisms $\sigma$ of $K$ over $F$. The constants $c_i/[K:F]$ lie in $C_F$.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [A derivation extends to an extension field](derivation-extends-to-field-extensions.md), for the unique derivation of $K$, which commutes with every automorphism of $K$ over $F$.

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161, <https://doi.org/10.2140/pjm.1968.24.153>, proof of the Theorem, p. 159 (final case: apply each $\sigma\in\operatorname{Aut}(K/F)$ to the representation, sum over $\sigma$, and divide by $[K:F]$, noting that $\prod_\sigma\sigma u_i$ and $\sum_\sigma\sigma v$ lie in $F$).
