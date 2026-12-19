# Realizable-to-agnostic improper learning reduction

For bounded losses over finite label spaces, any realizable PAC learner converts into an improper agnostic PAC learner via an unlabeled sample-cover reduction, while over infinite label spaces discrete learnability characterizes agnostic learnability up to polynomial factors under approximate-triangle-inequality or lower-bounded losses.

Let $\mathcal{X}$ be a measurable domain, let $\mathcal{Y}$ be a finite label space, let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a hypothesis class with a bounded loss $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, 1]$ satisfying the identity of indiscernibles ($\ell(y, y') = 0 \iff y = y'$), and suppose $\mathcal{H}$ is realizably PAC learnable with sample complexity $n(\varepsilon, \delta) < \infty$ under a distribution family $\mathcal{D}$.

1. **Finite-label reduction (Hopkins–Kane–Lovett–Mahajan Theorem 1.2 / Theorem 5.3).** There exists an improper agnostic learner achieving excess risk at most $\varepsilon$ with probability at least $1 - \delta$ using sample complexity

$$
m(\varepsilon, \delta) = O\left(\frac{n(\varepsilon, \delta) + \log(1/\delta)}{\varepsilon^2}\right)
$$

(more precisely, in Theorem 5.3, $n(\eta \varepsilon, \delta / 2) + O(\log(\Pi_{\mathcal{H}}(n)/\delta)/\varepsilon^2)$ via running the realizable learner over empirical relabelings of an unlabeled sample to build a data-dependent hypothesis cover).
2. **Infinite label spaces (Proposition 6.1 and Theorem 1.3).** Proposition 6.1 proves that for every loss $\ell$ on $\mathbb{R}$ that is continuous in its first argument and satisfies the identity of indiscernibles, there exists a hypothesis class over $Y = [0, 2]$ that is realizably learnable yet not agnostically learnable; Theorem 1.3 proves that for losses that are (probably) upper bounded and either bounded below or satisfy a $c$-approximate triangle inequality, agnostic learnability is equivalent (up to polynomial factors) to discrete learnability (existence of learnable $\varepsilon$-discretizations).

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Learners and proper outputs for a general loss](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)

## Proof depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Generalization bound for sample compression schemes](../../../../generalization-bounds-and-concentration/generalization-bound-for-sample-compression-schemes.md)

## Expansion

A complete expansion follows Hopkins, Kane, Lovett, and Mahajan (2024, *TheoretiCS*):

1. **Learning-to-cover on an unlabeled sample.** Draw an unlabeled sample $S_U$ of size $n$ and run the realizable learner on all realizable labelings of $S_U$ (or subsamples thereof) to construct a finite cover $C(S_U)$ containing with high probability a hypothesis within $O(\varepsilon)$ of the population risk minimizer $h_{\mathrm{OPT}}$.
2. **Empirical risk minimization over the finite cover.** Use a fresh labeled validation sample of size $O(\log(|C(S_U)|/\delta)/\varepsilon^2)$ to select the empirically best predictor in $C(S_U)$ via Hoeffding's inequality.
3. **Discretization for infinite label spaces.** Establish Proposition 6.1 (constructing a realizably but not agnostically learnable class over $Y = [0, 2]$ for every loss continuous in its first argument with identity of indiscernibles) and extend the reduction to discretely learnable classes under Theorem 1.3's loss assumptions.

## Sources

- M. Hopkins, D. Kane, S. Lovett, and G. Mahajan, *Realizable learning is all you need*, TheoretiCS 3 (2024), Article 2 (conference version: COLT 2022, PMLR 178, 3015–3069), Theorem 1.2, Theorem 1.3, Theorem 5.3, and Proposition 6.1. <https://doi.org/10.46298/theoretics.24.2>
