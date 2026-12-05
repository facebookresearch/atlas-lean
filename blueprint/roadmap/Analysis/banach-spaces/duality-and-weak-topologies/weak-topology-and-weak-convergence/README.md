# Weak topology and weak convergence

- [Weakly convergent sequences are norm-bounded](bdd-above-norm-range-of-forall-tendsto.md)
- [Weak lower semicontinuity of the norm](norm-le-liminf-norm-of-forall-tendsto.md)
- [Bounded operators preserve weak convergence](tendsto-apply-of-forall-tendsto.md)
- [Weak convergence gives convergence under every functional](forall-tendsto-of-tendsto-weak-space.md)
- [Convergence under every functional gives weak convergence](tendsto-weak-space-of-forall-tendsto.md)
- [Weakly convergent sequences are norm-bounded (weak topology form)](bdd-above-norm-range-of-tendsto-weak-spa.md)
- [Weak lower semicontinuity of the norm (weak topology form)](norm-le-liminf-norm-of-tendsto-weak-spac.md)
- [Bounded operators preserve weak convergence (weak topology form)](tendsto-weak-space-apply-of-tendsto-weak.md)
- [Finitely many functionals have a common nonzero kernel vector](exists-ne-zero-forall-dual-apply-eq-zero.md)
- [Weakly open sets contain lines through each point](exists-line-subset-of-is-open.md)
- [Weakly open sets are unbounded in infinite dimensions](exists-norm-gt-of-is-open.md)
- [Open unit ball is not weakly open in infinite dimensions](not-is-open-image-ball.md)
- [Unit sphere is not weakly open in infinite dimensions](not-is-open-image-sphere.md)
- [Weak closure of the unit sphere is the closed unit ball](closure-image-sphere-eq-image-closed-bal.md)
- [Unit sphere is not weakly closed in infinite dimensions](not-is-closed-image-sphere.md)
- [Unit sphere is not weakly compact in infinite dimensions](not-is-compact-image-sphere.md)
- [Weak topology equals norm topology in finite dimensions](is-open-map-to-weak-space-clm-of-finite.md)
- [Weak topology is strictly coarser in infinite dimensions](not-is-open-map-to-weak-space-clm-of-inf.md)

## Chapters and statements

- [Reflexive compactness and minimization](reflexive-compactness-and-minimization/README.md)

## A metrizable weak unit ball forces a norm-separable dual

Let $E$ be a normed space over $\mathbb K=\mathbb R$ or $\mathbb C$, and let $E'$ be its continuous linear dual, with the operator norm. Give the closed unit ball $B_E$ the subspace topology from the weak topology $\sigma(E,E')$. If $B_E$ is metrizable, then $E'$ is norm-separable. In fact, the proof needs only a countable neighbourhood base at $0$ in $B_E$, not completeness of $E$ or compactness of its ball.

**Proof.** Fix a countable neighbourhood base $(U_n)$ at $0$ in $B_E$. For each $n$, choose a finite set $F_n\subset E'$ and $\delta_n>0$ such that

$$
V_n=\{x\in B_E: |g(x)|<\delta_n\text{ for every }g\in F_n\}\subset U_n.
$$

These finite tests exist by the definition of the relative weak topology. The countable set $D=\bigcup_n F_n$ is chosen once, independently of the functional to be approximated.

Fix $\varphi\in E'$ and $\varepsilon>0$. Choose $n$ so that $U_n\subset\{x\in B_E:|\varphi(x)|<\varepsilon/2\}$, and put $M=\bigcap_{g\in F_n}\ker g$. Every point of $M\cap B_E$ lies in $V_n$. Thus $\lVert\varphi|_M\rVert\le\varepsilon/2$: for nonzero $x\in M$, apply the bound to $x/\lVert x\rVert$ and rescale.

By Hahn–Banach, $\varphi|_M$ extends to $h\in E'$ with the same norm. Then $\varphi-h$ vanishes on $M$, so it factors through the finite evaluation map $x\mapsto(g(x))_{g\in F_n}$. The induced linear functional on its image extends linearly to $\mathbb K^{F_n}$ and is a linear combination of the coordinate functionals. Hence $s=\varphi-h$ belongs to $\operatorname{span}_{\mathbb K}F_n$ and $\lVert\varphi-s\rVert\le\varepsilon/2$. This gives norm approximation, not just a family separating points.

It follows that $\operatorname{span}_{\mathbb K} D$ is norm-dense in $E'$. Approximating the finitely many coefficients in each sum by elements of $\mathbb Q$ (or $\mathbb Q+i\mathbb Q$ in the complex case) gives a **countable** norm-dense subset of $E'$.

**Source.** F. Paulin, *Topologie, analyse et calcul différentiel* (2008–09), [Proposition 6.23(2), pp. 195–196](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=195). Paulin states this converse but does not prove it there.
