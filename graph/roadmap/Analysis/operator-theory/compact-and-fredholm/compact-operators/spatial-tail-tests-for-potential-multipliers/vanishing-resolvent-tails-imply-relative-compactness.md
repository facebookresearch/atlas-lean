# Vanishing resolvent tails imply relative compactness

Let $H_0=-\Delta$ on $D(H_0)=H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, and set $R_0(z)=(H_0-zI)^{-1}$ for $z\in\rho(H_0)$. Let $V$ denote multiplication by a measurable function on its maximal $L^2$ domain. Assume $D(H_0)\subset D(V)$ and for every $a>0$ there is $b_a\ge0$ such that $\|Vu\|_2\le a\|H_0u\|_2+b_a\|u\|_2$ for $u\in D(H_0)$. Suppose that at a fixed $z\in\rho(H_0)$ the exterior products satisfy

$$\lim_{R\to\infty}\bigl\|\mathbf1_{\{|x|\ge R\}}\,V R_0(z)\bigr\|=0$$

in operator norm on $L^2$. Then $V$ is compact relative to $H_0$: $VR_0(z)$ is a compact operator. This is an operator-domain hypothesis, not merely a relative quadratic-form bound.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Interior and exterior estimate for a resolvent product](interior-and-exterior-estimate-for-a-resolvent-product.md): choose the radius for the tail, then the relative-bound coefficient for the bounded localized graph term; with both fixed let the sequence index tend to infinity.
- [Compact operators send weakly null sequences to norm null sequences](../../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): after the radius has been fixed, the localized free resolvent sends a weakly null sequence to zero in norm; this link supplies only that direction.
- [Weakly convergent sequences are norm-bounded](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): the input norms are uniformly bounded, so the exterior norm estimate is uniform on the sequence.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md)

## Expansion

Attach compactness of $\phi R_0(z)$ for a compactly supported smooth multiplier (Lemma 7.21), and the Hilbert-space converse from weakly null inputs to compactness (Lemma 6.9), as used in the proof of Lemma 11.5, pp. 280–281.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, Lemma 11.5, pp. 280–281; §5.2, (5.17), pp. 151–152, §6.2, Lemma 6.9, pp. 162–163, and §7.4, Lemma 7.21 and localized resolvent (7.46), pp. 200–201.
