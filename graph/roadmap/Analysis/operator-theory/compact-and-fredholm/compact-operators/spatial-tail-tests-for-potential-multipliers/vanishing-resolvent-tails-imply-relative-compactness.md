# Vanishing resolvent tails imply relative compactness

Let $H_0=-\Delta$ on $D(H_0)=H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, and set $R_0(z)=(H_0-zI)^{-1}$ for $z\in\rho(H_0)$. Let $V$ denote multiplication by a measurable function on its maximal $L^2$ domain. Assume $D(H_0)\subset D(V)$ and for every $a>0$ there is $b_a\ge0$ such that $\|Vu\|_2\le a\|H_0u\|_2+b_a\|u\|_2$ for $u\in D(H_0)$. Suppose that at a fixed $z\in\rho(H_0)$ the exterior products satisfy

$$\lim_{R\to\infty}\bigl\|\mathbf1_{\{|x|\ge R\}}\,V R_0(z)\bigr\|=0$$

in operator norm on $L^2$. Then $V$ is compact relative to $H_0$: $VR_0(z)$ is a compact operator. This is an operator-domain hypothesis, not merely a relative quadratic-form bound.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): at $k=p=2$, apply the weak-derivative definition to the real and imaginary parts for complex $L^2$.
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Interior and exterior estimate for a resolvent product](interior-and-exterior-estimate-for-a-resolvent-product.md): choose the radius for the tail, then the relative-bound coefficient for the bounded localized graph term; with both fixed let the sequence index tend to infinity.
- [Compact operators send weakly null sequences to norm null sequences](../../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): after the radius has been fixed, the localized free resolvent sends a weakly null sequence to zero in norm; this link supplies only that direction.
- [Weakly convergent sequences are norm-bounded](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): the input norms are uniformly bounded, so the exterior norm estimate is uniform on the sequence.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): $1-\phi=(1-\phi)\mathbf1_{\{|x|\ge R\}}$ and $|1-\phi|\le1$, so the exterior norm in the cutoff estimate is at most the assumed tail norm. This uses the tail of the output $VR_0(z)v$, not boundedness of $V$ on all of $L^2$.
- [Bounded inverse theorem](../../../bounded-operators/uniform-boundedness-and-open-mapping/bounded-inverse-theorem.md): $H_0-z:H^2\to L^2$ is bounded in the Sobolev norm and bijective at a resolvent point, so $R_0(z):L^2\to H^2$ is bounded.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): restrict the bounded $H^2$ outputs to an open ball containing the cutoff support. The compact $H^1\to L^2$ embedding there, followed by bounded multiplication by the cutoff and extension by zero in $L^2$, gives compactness of $\phi R_0(z)$.
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): its bounded-sequence conclusion at $k=0,p=2$ gives a weakly convergent subsequence in $L^2$ (apply it successively to real and imaginary parts). Subtract the weak limit and use the weak-null estimate to obtain a norm-convergent image subsequence.
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): the bounded unit-ball image is relatively compact by this subsequence test in norm. For a sequence in its closure, approximate the $j$th term by an image point within $1/j$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, Lemma 11.5, pp. 280–281; §5.2, (5.17), pp. 151–152, §6.2, Lemma 6.9, pp. 162–163, and §7.4, Lemma 7.21 and localized resolvent (7.46), pp. 200–201. Teschl obtains localized free-resolvent compactness from the position/Fourier multiplier lemma; local Rellich compactness is an alternative verification of that input. The weak-subsequence step in Lemma 6.9 uses Lemma 1.13, p. 56.
