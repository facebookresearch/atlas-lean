# Weak-star closedness of the cone of bounded claims under NFLVR

Let $S$ be a càdlàg $\mathbb R^d$-valued semimartingale on a filtered probability space satisfying the usual conditions, with finite horizon $T$. For a predictable $S$-integrable portfolio $H$, write $G=H\cdot S$ for the vector stochastic integral starting at zero. The portfolio is admissible if $G_t\ge -a$ almost surely for all $0\le t\le T$, for some deterministic $a\ge 0$ depending on $H$.

Let $K$ consist of the terminal gains $G_T$ of admissible portfolios, and set $C_0=K-L^0_+$ and $C=C_0\cap L^\infty$, with all spaces taken over the terminal probability space. Thus $C$ consists of bounded claims dominated by an admissible terminal gain. If the market satisfies no free lunch with vanishing risk, meaning $\overline C^{\,\lVert\cdot\rVert_\infty}\cap L^\infty_+=\{0\}$, then $C$ itself is closed in $\sigma(L^\infty,L^1)$, the topology of integration against $L^1$ random variables.

## Depends on

- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)
- [The dual of $L^1$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Krein–Smulian theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-smulian.md)

## Expansion

The remaining proof ingredient is Fatou closedness of $C_0$: under NFLVR, if $f_n\in C_0$ share a deterministic lower bound and converge almost surely to a finite $f$, then $f\in C_0$. State and link this result independently of the existence of a martingale measure. It supplies the limit step on bounded slices of $C$; Krein–Smulian then gives weak-star closedness.

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), Chapter 1, Definition 5.1 and Theorem 5.7.
- C. Cuchiero and J. Teichmann, “A convergence result for the Emery topology and a variant of the proof of the fundamental theorem of asset pricing,” *Finance and Stochastics* 19(4), 743–761. See [arXiv:1406.5414](https://arxiv.org/abs/1406.5414), version 2 (July 2014), end of §2 (Kabanov’s Theorem 1.2) and §3(i) (the equivalence between weak-star closedness of $C$ and Fatou closedness of $C_0$).
