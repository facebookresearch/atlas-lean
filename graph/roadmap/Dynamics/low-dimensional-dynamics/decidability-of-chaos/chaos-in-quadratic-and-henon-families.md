# Positive Lyapunov exponents and SRB measures in the quadratic and Hénon families are undecidable over the reals

In the Blum–Shub–Smale model of computation over the reals, the sets of parameters for which a quadratic map or a Hénon map has a positive Lyapunov exponent, or an SRB measure, are undecidable, while positivity of topological entropy in the quadratic family is decidable.

Let $Q_a(x) = 1 - a x^2$ ($a, x \in \mathbb{R}$) be the quadratic family and $H_{a,b}(x, y) = (1 - a x^2 + y, b x)$ the Hénon maps.

- The Lyapunov exponent of $Q_a$ is $\lambda(Q_a) = \limsup_{n \to \infty} \frac{1}{n} \log |DQ_a^n(1)|$, and that of $H_{a,b}$ is $\lambda(H_{a,b}) = \limsup_{n\to\infty} \frac{1}{n}\log \|DH_{a,b}^n(z_0)(0,1)\|$ for a critical point $z_0$ in the sense of Benedicks and Carleson.
- An SRB measure for $Q_a$ is an invariant measure absolutely continuous with respect to Lebesgue measure; for $H_{a,b}$ it is an invariant measure with a positive Lyapunov exponent almost everywhere whose conditional measures on unstable manifolds are absolutely continuous with respect to the induced Lebesgue measure.
- For a fixed small $b_0 > 0$ let $\exp^+(Q)$ and $\mathrm{srb}(Q)$ be the sets of $a \in (0, 2]$ for which $Q_a$ has a positive Lyapunov exponent, respectively an SRB measure; let $\exp^+(H)$ and $\mathrm{srb}(H)$ be the corresponding sets of $(a, b) \in (0, 2] \times (-b_0, b_0)$ for $H_{a,b}$; and let $\mathrm{ent}^+(Q)$ be the set of $a \in (0, 2]$ for which $Q_a$ has positive topological entropy, the entropy being that of $Q_a$ restricted to the interval $[-1, 1]$, which $Q_a$ maps into itself for $a \in (0, 2]$.
- Decidability is in the sense of Blum, Shub and Smale for machines over $\mathbb{R}$: a set $S \subseteq \mathbb{R}^n$ is a *halting set* if some such machine halts exactly on the inputs in $S$, and $\Omega \subseteq \mathbb{R}^n$ is *decidable* if $\Omega$ and its complement are halting sets.

**Theorem.** The sets $\exp^+(Q)$, $\exp^+(H)$, $\mathrm{srb}(Q)$ and $\mathrm{srb}(H)$ are undecidable. The set $\mathrm{ent}^+(Q)$ is decidable (Theorem A of the source).

## Depends on


- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Topological entropy of a self-map of a compact space](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)
- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on


- [Basic semialgebraic sets](basic-semialgebraic-set.md)
- [Attracting periodic points of real maps](attracting-periodic-point.md)
- [Real intervals are Blum–Shub–Smale decidable](real-intervals-are-decidable.md)

## Expansion

The computational model is the Blum–Shub–Smale model over $\mathbb R$, with exact real arithmetic and comparisons. The undecidability argument uses the Blum–Shub–Smale theorem that a halting set is a countable union of basic semialgebraic sets and the finiteness of the connected components of each basic semialgebraic set. Together these give at most countably many components for a halting set, and thus for a decidable set.

For $\exp^+(Q)$, Benedicks and Carleson supply a positive-Lebesgue-measure subset of parameters. The empty-interior argument uses both the exclusion of attracting cycles by a positive critical-value Lyapunov exponent and the open density of parameters with attracting cycles, due to Graczyk–Świątek and Lyubich. For $\mathrm{srb}(Q)$, Jakobson supplies a positive-Lebesgue-measure subset, and empty interior uses the exclusion of attracting cycles by an absolutely continuous invariant measure in this family together with the same density theorem. In either case, a subset of the real line with empty interior has only singleton connected components; containing a positive-measure subset then forces uncountably many components. This contradicts the component bound for decidable sets.

The proposed reductions for $\exp^+(H)$ and $\mathrm{srb}(H)$ query a Hénon decider at $(a,0)$ for $a\in(0,2]$ and reject inputs outside that interval. The identity $H_{a,0}(x,0)=(Q_a(x),0)$ gives the restricted dynamics, but each reduction also needs a two-way comparison of the corresponding parameter memberships. Section 2(a) explicitly gives only the implication from Hénon positivity to quadratic positivity. The SRB comparison likewise needs justification for the degenerate map at $b=0$.

For $\mathrm{ent}^+(Q)$, the entropy argument uses the monotonicity of $a\mapsto h_{\mathrm{top}}(Q_a)$ and the resulting fact that its positive set is an interval. Interval decidability then gives the computational conclusion. Carleson and Smale raised the motivating question; Section 4 of the source leaves decidability of positive topological entropy for Hénon maps open.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
