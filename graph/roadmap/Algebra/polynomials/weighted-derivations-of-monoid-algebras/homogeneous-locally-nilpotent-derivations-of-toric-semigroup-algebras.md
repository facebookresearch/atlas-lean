# Homogeneous locally nilpotent derivations of toric semigroup algebras

Let $k$ be a field of characteristic zero. Let $N$ be a lattice (a free abelian group of finite rank), $M=\operatorname{Hom}(N,\mathbb Z)$ its dual, and $\langle m,v\rangle=m(v)$ their pairing. For a pointed rational polyhedral cone $\sigma\subseteq N_{\mathbb Q}=N\otimes_{\mathbb Z}\mathbb Q$, let

$$
S=\sigma^\vee\cap M=\{m\in M:\langle m,v\rangle\ge 0\text{ for every }v\in\sigma\}.
$$

Here pointed means that $\sigma$ contains no line. The semigroup algebra $A=k[S]$ has basis $\chi^m$ for $m\in S$, with $\chi^m\chi^{m'}=\chi^{m+m'}$. Grade it by $M$, giving $\chi^m$ degree $m$. A $k$-derivation has degree $e$ if it maps $A_m$ into $A_{m+e}$ for every $m\in M$, where the component is zero off $S$; it is locally nilpotent if each element is killed by some iterate.

Choose an extremal ray of $\sigma$ (a one-dimensional face), with primitive lattice generator $u\in N$. Take $e\in M$ such that

$$
\langle e,u\rangle=-1,\qquad \langle e,u'\rangle\ge 0\quad\text{for every primitive generator }u'\text{ of another extremal ray}.
$$

Define the $k$-linear operator $D_{u,e}$ first on the group algebra $k[M]$ by

$$
D_{u,e}(\chi^m)=\langle m,u\rangle\,\chi^{m+e}\qquad(m\in M),
$$

with the integer multiplier read in $k$. Its restriction to $A$ is a homogeneous locally nilpotent derivation of degree $e$. Its kernel **in $A$** is $k[S\cap u^\perp]$, where $u^\perp$ is defined by $\langle m,u\rangle=0$. Conversely, every nonzero homogeneous locally nilpotent $k$-derivation of $A$ is $\lambda D_{u,e}|_A$ for some such $u,e$ and some $\lambda\in k^\times$.

## Depends on


- [Finitely generated cone](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/fg-cone.md) and [Pointed polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-pointed.md) give the real-coordinate conventions; here the cone has lattice generators and the pairing is extended over $\mathbb Q$ (§1.1 and §2, v2, pp. 3, 9).
- [Weighted derivation of a basis term](weighted-derivation-single.md) gives the unshifted multiplier $\langle m,u\rangle$; multiplication by $\chi^e$ in $k[M]$ supplies the exponent shift in Notation 2.1 (v2, p. 9).
- A $k$-derivation is $k$-linear and obeys the product rule; local nilpotence and the grading convention are those of §1.2 and Definition 1.9 (v2, p. 7).
- [Shifted weight derivation on a lattice algebra](shifted-lattice-weight-derivation.md)

## Proof depends on


- Lemma 2.4 (v2, pp. 9–10) characterizes the allowed $e$ by $e\notin S$ and $m+e\in S$ for every $m\in S$ outside the face $u^\perp\cap\sigma^\vee$.
- Remark 2.2 and Lemma 2.6 (v2, pp. 9–10) use the drop in the integer weight at each nonzero step to obtain local nilpotence and identify the kernel with the algebra of the face.
- In the converse, Lemma 1.7 and the proof of Theorem 2.7 (v2, pp. 7, 10) use factorial closure and codimension one of the kernel together with homogeneity to identify the extremal ray and recover the derivation up to a scalar.
- [Translation criterion for a toric root](toric-root-translation-criterion.md)
- [Locally nilpotent restriction of a shifted weight derivation](toric-shifted-derivation-restriction.md)
- [Kernel of the restricted shifted weight derivation](toric-shifted-derivation-kernel.md)

## Expansion

Establish the converse for a nonzero homogeneous locally nilpotent derivation. Use homogeneity, factorial closure, and codimension one to describe its kernel by a hyperplane section of the semigroup, then use local nilpotence to show that the section is a facet and identify the dual extremal ray. Prove that the degree lies outside $S$ and translates every lattice exponent outside the facet back into $S$, so the translation criterion applies. Recover the derivation as a nonzero scalar multiple of the shifted weight derivation for that ray and degree. Include the case $\sigma=\{0\}$, where there is no extremal ray and there must be no nonzero homogeneous locally nilpotent derivation.

## Sources

- Alvaro Liendo, [*Affine $\mathbb T$-varieties of complexity one and locally nilpotent derivations*](https://doi.org/10.1007/s00031-010-9089-2), *Transformation Groups* **15** (2010), no. 2, 389–425. Locators for [arXiv:0812.0802v2](https://arxiv.org/abs/0812.0802v2): field and lattice conventions p. 3; §1.2, Lemma 1.7 and Definition 1.9 p. 7; §2, Notation 2.1, Remark 2.2 and Definition 2.3 p. 9; Lemmas 2.4 and 2.6, Theorem 2.7 and proof pp. 9–10.
- Mathlib, [`Derivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L42-L51), for the linear map and its Leibniz rule with values in the algebra itself.
