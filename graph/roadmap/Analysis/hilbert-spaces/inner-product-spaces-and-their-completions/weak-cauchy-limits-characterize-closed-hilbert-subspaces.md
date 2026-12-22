# Weak Cauchy limits characterize closed Hilbert subspaces

Let $M$ be a linear subspace of a separable complex Hilbert space $H$, with inner product linear in its second argument. Then $M$ is norm closed if and only if every weak Cauchy sequence in $M$ has a weak limit in $M$.

Both conditions on the sequence are tested in the ambient space: $(u_n)$ is weak Cauchy when $(\langle v,u_n\rangle)$ is Cauchy in $\mathbb C$ for every $v\in H$, and $u$ is a weak limit when those scalars converge to $\langle v,u\rangle$ for every $v\in H$. The conclusion does not require $u_n$ to converge in norm.

## Depends on

- [Hilbert space](hilbert-space.md): the ambient space is complete in its inner-product norm.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to the norm topology.
- [Closed submodule of a module equipped with a topology](../../../Topology/topological-modules/closed-linear-subspace.md): closedness refers to the ambient norm metric, not completeness in a stronger norm on the subspace.

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): given a weak Cauchy sequence, set $L_n(v)=\langle u_n,v\rangle$. For every $v$ these scalar values are Cauchy by conjugation, hence bounded and convergent. The linear functionals $L_n$ are bounded by Cauchy–Schwarz. Uniform boundedness gives $\sup_n\|L_n\|<\infty$, so $L(v)=\lim_n L_n(v)$ is a bounded linear functional on $H$.
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md): write $L(v)=\langle u,v\rangle$ for a vector $u\in H$. Taking conjugates shows that $u_n$ tends weakly to $u$ in $H$.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): if $M$ is closed, decompose $u=m+w$ with $m\in M$ and $w\in M^\perp$. Since $\langle w,u_n\rangle=0$ for all $n$, the weak limit gives $0=\langle w,u\rangle=\|w\|^2$. Thus $u\in M$.
- [Cauchy–Schwarz inequality in an inner product space](cauchy-schwarz.md): conversely, for any $a$ in the norm closure choose $u_n\in M$ with $\|u_n-a\|<1/n$ for $n\ge1$. Then $|\langle v,u_n-a\rangle|\le\|v\|\,\|u_n-a\|$, so $u_n$ tends weakly to $a$ and is weak Cauchy. Its assumed weak limit $u\in M$ must equal $a$: testing against $v=a-u$ gives $\|a-u\|^2=0$. Hence $M$ contains its closure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=70), AMS Graduate Studies in Mathematics 157 (2014). The closed-subspace criterion is posed as an exercise in §1.6, Problem 1.20, printed p. 58. See the weak Cauchy definition and Lemma 1.12(ii,iii), p. 56, and §1.3, (1.30) and Theorem 1.8, p. 50. The separability convention appears in §1.2, p. 48.
