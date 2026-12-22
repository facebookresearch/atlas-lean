# The logarithmic term of the modulus at a zero or pole

Let $h$ be holomorphic on a punctured disc about $0$. Suppose that $h$ extends holomorphically with a zero of finite order $k\ge 1$, or that $h$ has a pole of order $k\ge 1$. Set $m=k$ in the first case and $m=-k$ in the second. On a sufficiently small punctured disc,

$$\log|h(z)|=m\log|z|+u(z),$$

where $u$ is real-valued and harmonic on the **whole** smaller disc, including its center. In particular $\log|h(z)|$ is negative sufficiently near a zero and positive sufficiently near a pole. No logarithm of $h$ on the punctured disc is required.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): holomorphy is required off the origin, and at the origin as well for the extension in the zero case.
- [Multiplicity of a pole](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): a pole of multiplicity $k$ contributes signed order $-k$.
- [Multiplicity from the first nonzero Taylor coefficient](../local-normal-form-of-holomorphic-functions/multiplicity-from-the-first-nonzero-coefficient.md): the order $k$ of a zero is the index of the first nonzero Taylor coefficient.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): only the real logarithm at positive arguments is used.
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity of the remainder includes the origin, in the two real coordinates of the plane.

## Proof depends on

- [The divided differences at the base point are the Taylor coefficients](iterate-dslope-self.md): in the zero case let $h_0=h$ denote the holomorphic extension and form the successive divided differences $h_j$ at zero. Their values $h_j(0)$ are the Taylor coefficients, so $h_j(0)=0$ for $j<k$ and $h_k(0)\ne0$.
- [The divided differences of a holomorphic function are holomorphic](differentiable-on-iterate-dslope.md): each $h_j$ is holomorphic. Because the earlier values at zero vanish, the recursion off zero gives $h(z)=z^k h_k(z)$. Thus $h=z^m\psi$ there with $\psi$ holomorphic and nonzero at zero.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](riemann-removable-singularity.md): in the pole case, $k$ is the least positive integer for which $z^k h(z)$ is bounded near zero. Extend that product holomorphically across zero as $\psi$. If $\psi(0)=0$, its first divided difference is holomorphic and equals $z^{k-1}h(z)$ off zero, making this bounded near zero. This contradicts minimality for $k>1$ and the pole condition for $k=1$. Thus $h=z^m\psi$ with $\psi(0)\ne0$ in this case too.
- [The logarithm of the norm is harmonic on the punctured plane](../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): the real function $w\mapsto\log|w|$ is harmonic wherever $w\ne0$.
- [Harmonic functions composed with holomorphic maps are harmonic](../../../../potential-theory/comp-analytic-at.md): shrink the disc so that $\psi$ has no zero there. Composing the preceding harmonic function with $\psi$ gives $u=\log|\psi|$, harmonic across zero. Taking moduli in the factorization gives $|h(z)|=|z|^m|\psi(z)|$, hence the logarithm identity. The remainder stays bounded near zero, whereas $\log|z|\to-\infty$; this gives the two signs.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=184), v1.10 (November 5, 2026), §7.3.1, paragraph between the proof of Theorem 7.3.1 and the statement of Theorem 7.3.2, printed p. 184. The signed-order factorization is also given just after Definition 5.2.4 on [p. 126](https://www.jirka.org/ca/ca.pdf#page=126). Proposition 7.1.7 on [p. 168](https://www.jirka.org/ca/ca.pdf#page=168) states harmonicity of the log modulus of a nonvanishing holomorphic function; its proof is posed as an exercise in Exercise 7.1.1.
- Pinned Mathlib: [the factorization for finite meromorphic order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L94-L100) and [harmonicity of the log norm at a nonzero analytic value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Constructions.lean#L107-L112) are separate inputs.
