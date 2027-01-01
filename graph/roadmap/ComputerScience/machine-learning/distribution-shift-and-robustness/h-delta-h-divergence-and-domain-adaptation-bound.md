# H-Delta-H divergence and domain adaptation bound

Let $D_S$ and $D_T$ be source and target distributions on $X \times \{0,1\}$ with marginals $D_S^X$, $D_T^X$, and
let $H$ be a nonempty class of measurable binary classifiers with finite VC dimension $d$. Write $\varepsilon_S(h)$, $\varepsilon_T(h)$ for the
labelled errors, $d_{H\Delta H}(D_S^X, D_T^X) = 2 \sup_{h, h' \in H} \lvert \Pr_{D_S^X}(h \ne h') - \Pr_{D_T^X}(h \ne h') \rvert$
and $\lambda = \inf_{h \in H} (\varepsilon_S(h) + \varepsilon_T(h))$. Then for every $h \in H$,
$\varepsilon_T(h) \le \varepsilon_S(h) + \tfrac12 d_{H\Delta H}(D_S^X, D_T^X) + \lambda$. Fix $0<\delta<1$. If $U_S$ and $U_T$ are independent unlabelled iid
samples of size $m \ge 1$ from the two marginals, then with probability at least $1 - \delta$, for every $h \in H$,
$\varepsilon_T(h) \le \varepsilon_S(h) + \tfrac12 \hat d_{H\Delta H}(U_S, U_T) + 4\sqrt{(2d\log(2m) + \log(2/\delta))/m} + \lambda$
(Ben-David et al., Theorem 2), under the measurability conditions needed for the suprema.

## Expansion

- Define, for distributions $D_S$, $D_T$ on $X$ and measurable functions $h,f\colon X\to\{0,1\}$, the disagreements $\varepsilon_S(h,f)=\mathbb E_{x\sim D_S}|h(x)-f(x)|$ and $\varepsilon_T(h,f)=\mathbb E_{x\sim D_T}|h(x)-f(x)|$ (Ben-David et al., 2010, Section 3).
- Define, for a class $H$ of measurable binary classifiers on $X$, the $H$-divergence $d_H(D,D')=2\sup_{h\in H}|\Pr_D[h=1]-\Pr_{D'}[h=1]|$ and the symmetric difference class $H\Delta H$ of the functions $x\mapsto h(x)\oplus h'(x)$ with $h,h'\in H$ (Ben-David et al., 2010, Definitions 1 and 3).
- Prove that $|\varepsilon_S(h,h')-\varepsilon_T(h,h')|\le\frac12d_{H\Delta H}(D_S,D_T)$ for all $h,h'\in H$ (Ben-David et al., 2010, Lemma 3).
- Prove that $\varepsilon(f_1,f_2)\le\varepsilon(f_1,f_3)+\varepsilon(f_2,f_3)$ for all measurable labeling functions $f_1,f_2,f_3$, for the disagreement under either distribution (used without proof in Ben-David et al., 2010, proof of Theorem 2, citing Ben-David, Blitzer, Crammer and Pereira, 2006, and Crammer, Kearns and Wortman, 2008).
- Under the standing measurability assumptions on the classifiers and suprema, prove that if $H$ has VC dimension $d$ and $U$, $U'$ are independent iid samples of size $m\ge 1$ from $D$, $D'$, then for every $\delta\in(0,1)$, with probability at least $1-\delta$, $d_H(D,D')\le\hat d_H(U,U')+4\sqrt{(d\log(2m)+\log(2/\delta))/m}$ (stated without proof in Ben-David et al., 2010, Lemma 1).
- Under the same measurability assumptions, on any $s$ points the disagreement trace is determined by two traces of $H$. Thus the growth functions satisfy $\Pi_{H\Delta H}(s)\le \Pi_H(s)^2$. Use the squared count in the empirical Rademacher bound on each sample of $m$ points: Sauer’s bound gives $\Pi_H(m)\le (m+1)^d\le (2m)^d$, hence $\log \Pi_{H\Delta H}(m)\le 2d\log(2m)$. Center the binary traces at $1/2$ when bounding their Rademacher averages, and allocate failure probability $\delta/4$ to each of the two deviation directions for each marginal. The factor $2d$ here bounds the growth exponent, not the VC dimension of $H\Delta H$ (compare Ben-David et al., 2010, proof of Theorem 2) (not read; unverified).

This node states a precise result. A good expansion adds a page for the pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: VC dimension of a class of binary functions.

## Depends on

- [The 0-1 loss as an abstract loss](../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)

## Proof depends on

- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)

## Sources

- S. Ben-David, J. Blitzer, K. Crammer, A. Kulesza, F. Pereira and J. W. Vaughan, *A theory of learning from different domains*, Machine Learning 79 (2010) 151–175: Lemma 3, Theorem 2 and its proof (the deterministic bound from Lemma 3 and the triangle inequality), and Lemma 1. <https://www.alexkulesza.com/pubs/adapt_mlj10.pdf>
