# Stone–von Neumann uniqueness theorem

Fix $n\ge1$. Every strongly continuous representation of the Weyl form of the canonical commutation relations for $n$ degrees of freedom on a separable complex Hilbert space is unitarily equivalent to a direct sum of copies of the Schrödinger representation on $L^2(\mathbb{R}^n)$, which is irreducible.

A representation of the Weyl relations on a complex Hilbert space $H$ is a pair $(U,V)$ of strongly continuous unitary representations of the additive group $\mathbb{R}^n$ on $H$ such that, with $a\cdot b=\sum_{k=1}^na_kb_k$,

$$
U(a)V(b)=e^{-ia\cdot b}\,V(b)U(a)\qquad(a,b\in\mathbb{R}^n).
$$

The Schrödinger representation $(U_S,V_S)$ acts on $L^2(\mathbb{R}^n)$, with Lebesgue measure, by translation and modulation:

$$
(U_S(a)\psi)(x)=\psi(x-a),\qquad(V_S(b)\psi)(x)=e^{ib\cdot x}\psi(x).
$$

The theorem states:

1. $(U_S,V_S)$ is a representation of the Weyl relations, and it is irreducible: the only closed subspaces of $L^2(\mathbb{R}^n)$ invariant under every $U_S(a)$ and every $V_S(b)$ are $\{0\}$ and $L^2(\mathbb{R}^n)$.
2. For every representation $(U,V)$ of the Weyl relations on a separable complex Hilbert space $H$ there are a countable set $J$ (finite or countably infinite, and empty exactly when $H=\{0\}$) and a unitary operator $W:H\to\bigoplus_{j\in J}L^2(\mathbb{R}^n)$ onto the Hilbert direct sum such that, for all $a,b\in\mathbb{R}^n$,

    $$
    WU(a)W^{-1}=\bigoplus_{j\in J}U_S(a),\qquad WV(b)W^{-1}=\bigoplus_{j\in J}V_S(b).
    $$

In particular, every irreducible representation of the Weyl relations on a nonzero separable complex Hilbert space is unitarily equivalent to the Schrödinger representation. The cardinality of $J$ is determined by $(U,V)$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Strongly Continuous Unitary Representation](../../../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)

## Proof depends on

- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

A good expansion splits off the irreducibility of the Schrödinger representation and the decomposition theorem. It needs pages for Hilbert direct sums of representations, for irreducibility and Schur's lemma for unitary representations, and for the Weyl operators $W(a,b)=e^{ia\cdot b/2}U(a)V(b)$ with the twisted product $W(a,b)W(a',b')=e^{-i(a\cdot b'-b\cdot a')/2}W(a+a',b+b')$. Von Neumann's proof uses the bounded operator

$$
P=(2\pi)^{-n}\int_{\mathbb{R}^{2n}}e^{-(|a|^2+|b|^2)/4}\,W(a,b)\,da\,db,
$$

a nonzero orthogonal projection in every nonzero representation with $P\,W(a,b)\,P$ a scalar multiple of $P$; each unit vector in its range generates a copy of the Schrödinger representation. These steps need weakly defined Bochner integrals of operator-valued functions and the Gaussian integrals that identify $P$ in the Schrödinger representation with the projection onto the span of $\pi^{-n/4}e^{-|x|^2/2}$.

## Related topics

- [Stone–von Neumann theorem for Heisenberg groups over local fields](../../../../../RepresentationTheory/automorphic-representations/theta-correspondence/stone-von-neumann-theorem.md) — its unitary form (item 2) with $F=\mathbb{R}$ gives uniqueness of the irreducible unitary representation with a given central character; this page also decomposes representations of arbitrary multiplicity as direct sums.
- [Heisenberg commutation relations and Fourier intertwining](../../../../harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md) — translation and modulation on $L^2(\mathbb{R}^d)$ in the $2\pi$-normalized convention.
- [No finite-dimensional canonical commutation relation](../../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/no-finite-dim-canonical-commutator.md)
- [Failure of Stone–von Neumann uniqueness for infinitely many degrees of freedom](failure-of-stone-von-neumann-infinite-dof.md)

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.1, Theorem (Stone–von Neumann–Mackey) (taken for $L=\mathbb{R}^n$; uses the $2\pi$-scaled commutation relation $[T_x,M_\chi]=e^{-2\pi i\chi(x)}$, equivalent to the Weyl relation above under $b\mapsto b/(2\pi)$).
- Brian C. Hall, *Quantum Theory for Mathematicians*, Graduate Texts in Mathematics 267, Springer, 2013, Chapter 14 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §22.4 and §26.3 (not read; unverified).
