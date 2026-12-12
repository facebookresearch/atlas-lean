# Failure of Stone–von Neumann uniqueness for infinitely many degrees of freedom

For countably infinitely many degrees of freedom, the Weyl canonical commutation relations have uncountably many pairwise unitarily inequivalent irreducible regular representations on separable Hilbert spaces, in contrast with the uniqueness theorem for finitely many degrees of freedom.

Let $\mathbb{R}^{(\mathbb{N})}$ be the real vector space of real sequences $a=(a_k)_{k\ge1}$ with only finitely many nonzero terms, and put $a\cdot b=\sum_ka_kb_k$, a finite sum. A regular representation of the Weyl relations over $\mathbb{R}^{(\mathbb{N})}$ on a complex Hilbert space $H$ is a pair of maps $U,V$ from $\mathbb{R}^{(\mathbb{N})}$ to the unitary operators on $H$ such that $U(0)=V(0)=I$, $U(a+a')=U(a)U(a')$, $V(b+b')=V(b)V(b')$,

$$
U(a)V(b)=e^{-ia\cdot b}\,V(b)U(a)\qquad(a,a',b,b'\in\mathbb{R}^{(\mathbb{N})}),
$$

and $t\mapsto U(ta)x$ and $t\mapsto V(tb)x$ are norm-continuous on $\mathbb{R}$ for all $a$, $b$ and $x\in H$. It is irreducible when $\{0\}$ and $H$ are the only closed subspaces invariant under every $U(a)$ and $V(b)$. Two representations $(U,V)$ on $H$ and $(U',V')$ on $H'$ are unitarily equivalent when some unitary $W:H\to H'$ satisfies $WU(a)=U'(a)W$ and $WV(b)=V'(b)W$ for all $a,b$.

The theorem states that there is a family $(U^{(s)},V^{(s)})_{s>0}$ of irreducible regular representations of the Weyl relations over $\mathbb{R}^{(\mathbb{N})}$, each on a separable complex Hilbert space, such that $(U^{(s)},V^{(s)})$ and $(U^{(s')},V^{(s')})$ are not unitarily equivalent whenever $s\ne s'$. One such family uses the Gaussian unit vectors $\Omega_s(x)=(s/\pi)^{1/4}e^{-sx^2/2}$ in $L^2(\mathbb{R})$. The representation $(U^{(s)},V^{(s)})$ acts on von Neumann's incomplete infinite tensor product $\bigotimes_{k\ge1}(L^2(\mathbb{R}),\Omega_s)$ by the Schrödinger representation of one degree of freedom in each factor,

$$
U^{(s)}(a)=\bigotimes_{k\ge1}U_S(a_k),\qquad V^{(s)}(b)=\bigotimes_{k\ge1}V_S(b_k),
$$

where $(U_S(\alpha)\psi)(x)=\psi(x-\alpha)$ and $(V_S(\beta)\psi)(x)=e^{i\beta x}\psi(x)$ on $L^2(\mathbb{R})$, and all but finitely many factors are the identity. Inequivalence for $s\ne s'$ reflects $\prod_{k\ge1}|\langle\Omega_s,\Omega_{s'}\rangle|=0$, equivalently $\sum_{k\ge1}\bigl(1-|\langle\Omega_s,\Omega_{s'}\rangle|\bigr)=\infty$, since $|\langle\Omega_s,\Omega_{s'}\rangle|=\bigl(2\sqrt{ss'}/(s+s')\bigr)^{1/2}<1$ is the same in every factor.

## Depends on

- [Stone–von Neumann uniqueness theorem](stone-von-neumann-uniqueness-weyl-ccr.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Stone–von Neumann uniqueness theorem](stone-von-neumann-uniqueness-weyl-ccr.md)

## Expansion

Attach three prerequisites. First, von Neumann's incomplete infinite tensor product $\bigotimes_{k\ge1}(H_k,\Omega_k)$ of Hilbert spaces $H_k$ along a sequence of unit vectors $\Omega_k\in H_k$: the completion of the span of the product vectors $\bigotimes_kx_k$ with $x_k=\Omega_k$ for all but finitely many $k$, which is separable when every $H_k$ is. Second, the irreducibility of the product action on it of irreducible representations of the factors, acting nontrivially on finitely many factors at a time. Third, the criterion for two reference sequences of unit vectors $(\Omega_k)$ and $(\Omega'_k)$ in the same spaces $H_k$: the two product representations are unitarily inequivalent when $\sum_k\bigl(1-|\langle\Omega_k,\Omega'_k\rangle|\bigr)=\infty$, that is, $\prod_k|\langle\Omega_k,\Omega'_k\rangle|=0$. The absolute values matter: the sequences $(\Omega_k)$ and $(e^{i\theta}\Omega_k)$ give the same representation for every real $\theta$.

## Sources

- Lars Gårding and Arthur Wightman, "Representations of the commutation relations", *Proceedings of the National Academy of Sciences of the United States of America* 40 (1954), 622–626.
- John von Neumann, "On infinite direct products", *Compositio Mathematica* 6 (1939), 1–77.
- Ola Bratteli and Derek W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2: Equilibrium States. Models in Quantum Statistical Mechanics*, 2nd ed., Texts and Monographs in Physics, Springer, 1997, §5.2.
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §26.3.
