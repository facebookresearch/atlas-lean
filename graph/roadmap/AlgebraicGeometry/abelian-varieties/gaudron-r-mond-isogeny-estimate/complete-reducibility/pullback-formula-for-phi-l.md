# Pullback formula for $\phi_L$

**Lemma (Milne, proof of Lemma 16.2(d)).** Let $f\colon B\to A$ be a homomorphism of abelian varieties over a field $k$, and let $L$ be an invertible sheaf on $A$. For an invertible sheaf $M$ on an abelian variety $X$, write $\phi_M\colon X\to X^\vee$ for its associated homomorphism to the dual abelian variety. If $f^\vee\colon A^\vee\to B^\vee$ is the dual of $f$, then as homomorphisms $B\to B^\vee$,

$$
\phi_{f^*L}=f^\vee\circ\phi_L\circ f.
$$

## Proof

For $X=A$ or $B$, let $m_X\colon X\times X\to X$ be addition and let $p_{1,X}$ and $p_{2,X}$ be the two projections. The normalized family defining $\phi_M$ is

$$
\mathcal M_X(M)=m_X^*M\otimes p_{1,X}^*(M^{-1})\otimes p_{2,X}^*(M^{-1}),
$$

where $M^{-1}$ is the dual invertible sheaf. Since $m_A\circ(f\times f)=f\circ m_B$ and $p_{i,A}\circ(f\times f)=f\circ p_{i,B}$ for $i=1,2$, pulling back the three factors gives $(f\times f)^*\mathcal M_A(L)\cong\mathcal M_B(f^*L)$.

Write $\mathcal P_X$ for the Poincaré sheaf on $X\times X^\vee$ and $1_X$ for the identity of $X$. By definition, $(1_A\times\phi_L)^*\mathcal P_A\cong\mathcal M_A(L)$ and $(1_B\times f^\vee)^*\mathcal P_B\cong(f\times 1_{A^\vee})^*\mathcal P_A$. Pull the second isomorphism back along $1_B\times(\phi_L\circ f)$. The resulting comparison is

$$
\begin{aligned}
(1_B\times(f^\vee\circ\phi_L\circ f))^*\mathcal P_B
&\cong(f\times f)^*(1_A\times\phi_L)^*\mathcal P_A\\
&\cong(f\times f)^*\mathcal M_A(L)\\
&\cong\mathcal M_B(f^*L).
\end{aligned}
$$

By the universal property of $\mathcal P_B$, the unique morphism $B\to B^\vee$ classifying this normalized family is $\phi_{f^*L}$.

## Depends on

- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for homomorphisms of abelian varieties
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for the Poincaré sheaf, its universal property, and the homomorphisms $\phi_M$ and $f^\vee$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §8, universal property of the dual abelian variety, p. 37; the normalized family defining $\phi_M$ following Proposition 8.14, pp. 39–40.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022, <https://www.jmilne.org/math/xnotes/AVs.pdf>: §11, opening paragraph, p. 17, for the identity defining the dual homomorphism; §16, proof of Lemma 16.2(d), p. 30, for the pullback formula.
