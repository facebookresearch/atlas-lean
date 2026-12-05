# Hermitian lifts across the full simplex boundary

Let $(p,\eta)\colon(\mathcal D,\Phi)\to(\mathcal E,\Psi)$ be a
Poincaré–Verdier projection and let $n\geq1$. Let $T_n$ be the reverse
face poset of the nonempty faces of $\Delta^n$, and $B_n$ its proper-face
subposet. With $\operatorname{Fm}$ denoting the space of all Hermitian
forms (the core of the Hermitian-object category), the map given by
quotient and restriction

$$
\operatorname{Fm}((\mathcal D,\Phi)^{T_n})\longrightarrow
\operatorname{Fm}((\mathcal E,\Psi)^{T_n})
\times_{\operatorname{Fm}((\mathcal E,\Psi)^{B_n})}
\operatorname{Fm}((\mathcal D,\Phi)^{B_n})
$$

is surjective on $\pi_0$. Thus the quotient simplex form and the full
boundary form lift together with the specified equivalence on their
common restriction. These are unshifted Hermitian cotensors; the assertion
neither requires the inputs to be Poincaré forms nor gives a Poincaré
filler for a full boundary.

## Proof sketch

Extract $X,Y,f,u,q_b$ and the comparison homotopy from the compact
boundary parameter. Apply the compact Hermitian quotient-lifting lemma
to get $g\colon Z\to X$ over $f$, a form value at $Z$ lifting $q_b$, and
the homotopy over the prescribed comparison. The cone associated to $g$
extends the boundary diagram to $T_n$. The new vertex value and the
lifted homotopy extend the Hermitian section on that cone. Their
compatibility over the prescribed homotopy gives an equivalence from its
quotient to the original simplex form relative to the boundary.
The separate surgery in the horn argument is not part of this lift.

## Depends on

- [Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-sequence.md)
- [The rho and ad constructions](../rho-and-l-theory/rho-ad-construction.md)
- [Cotensoring a hermitian category](../hermitian-diagrams-and-cobordism/hermitian-cotensor.md)
- [The right fibration of hermitian objects](../duality-and-forms/hermitian-object-right-fibration.md)

## Proof depends on

- [The compact parameter of a Hermitian simplex boundary](rho-boundary-form-compact-parameter.md)
- [Lifting compact hermitian data across a quotient](../rho-and-l-theory/compact-hermitian-quotient-lift.md)

## Expansion

1. Implement the Kan-level lift of the datum with its specified compatibility path. An objectwise lift, or a lift only after forgetting form homotopies, does not suffice.

## Sources

- Calmès et al., *Hermitian K-theory for stable ∞-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400, [DOI 10.4310/acta.2025.n235.n2.a1](https://doi.org/10.4310/acta.2025.n235.n2.a1). Numbered results and pages refer to the [author edition v5](https://arxiv.org/abs/2009.07224v5). Proof of Theorem 4.4.2, first (Hermitian boundary) step, using Lemma 4.4.3 (pp. 103–104).
