# Compactness of the channel-localized wave difference

In $L^2(\mathbb R^n)$ let $H_0=-\Delta$ and $H=H_0+V$ on $H^2(\mathbb R^n)$. Assume the real multiplication operator $V$ has relative operator bound below one: $H^2\subset D(V)$ and $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ there for constants $0\le a<1$, $b\ge0$. Assume short range, meaning that $r\mapsto\|\mathbf1_{\{|x|\ge r\}}V(H_0+iI)^{-1}\|$ is integrable in $dr$ on $[0,\infty)$. Write $\Omega_\pm=\operatorname{s-lim}_{t\to\pm\infty} e^{itH}e^{-itH_0}$. Both strong limits exist on all of $L^2(\mathbb R^n)$. For the dilation generator $D$ defined by $(e^{-isD}u)(x)=e^{-ns/2}u(e^{-s}x)$, let $P_+=\mathbf1_{(0,\infty)}(D)$ and $P_-=\mathbf1_{(-\infty,0)}(D)$. If $f\in C_c^\infty((0,\infty))$ is extended by zero to $\mathbb R$, each matched-sign operator

$$(\Omega_\pm-I)f(H_0)P_\pm$$

is compact. In particular, it takes weakly null sequences to sequences converging to zero in norm. The rightmost projection cuts the dilation spectrum, not the energy spectrum.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../free-schrodinger-propagator-dispersive-decay.md): the free group in the strong limit is $e^{-itH_0}=e^{it\Delta}$ on $L^2(\mathbb R^n)$, $n\ge1$. Its unitarity is used here; ordinary dispersive decay is not Perry’s dilation-channel estimate.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): apply the real weak-derivative definition at order two componentwise for this complex operator domain.
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../operator-theory/compact-and-fredholm/finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Weakly convergent sequences are norm-bounded](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): the input sequence is norm bounded, so one integrable scalar majorant works for the sequence.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply dominated convergence to the norms in the time integral after regularization, not directly to an unbounded operator-valued integrand.
- [Compact operators send weakly null sequences to norm null sequences](../../../operator-theory/compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): at any common nonreal $z$, $R_H(z)VR_{H_0}(z)=R_{H_0}(z)-R_H(z)$ is compact. At fixed time apply it to the weakly null sequence $e^{-isH_0}(H_0-zI)f(H_0)P_\pm\psi_n$; the operator acting on $\psi_n$ is bounded. This uses compactness to obtain norm convergence, not the converse.
- [Compact operators as a closed star ideal](../../../operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md)
- [Second resolvent formula on a common domain](second-resolvent-formula.md)
- [Compactness from norm convergence on weakly null sequences](compactness-from-weak-null-sequences.md)

## Expansion

Attach the Duhamel identity (12.13) on the matching time ray and the integrable majorant (12.32) obtained from the short-range tail bound and Perry’s estimate. Establish compactness of the resolvent difference under the stated short-range hypotheses as used in Lemma 12.8; the second resolvent formula identifies the difference but does not establish its compactness. Attach the removal of the auxiliary resolvent using the intertwining identity (12.8) in the proof of Lemma 12.10.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=302), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, (12.29)–(12.30), Lemma 12.7, (12.32)–(12.34), Lemma 12.10 and proof, pp. 289–291; §12.2, (12.19), (12.26), pp. 286–287; (10.8)–(10.9), p. 259; §12.1, (12.3), p. 283. For the time integral see (12.13), p. 285; for the Hilbert-space compactness equivalence see Lemma 6.9, pp. 162–163.
