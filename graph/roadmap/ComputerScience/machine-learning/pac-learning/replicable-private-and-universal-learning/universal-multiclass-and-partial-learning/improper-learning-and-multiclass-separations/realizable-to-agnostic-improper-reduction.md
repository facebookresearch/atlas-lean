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
- [Discretization of a hypothesis class under a loss](pac-hypothesis-class-discretization.md)

## Proof depends on


- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Generalization bound for sample compression schemes](../../../../generalization-bounds-and-concentration/generalization-bound-for-sample-compression-schemes.md)
- [Finite-label cover from a realizable learner](finite-label-cover-from-realizable-learner.md)
- [Independent validation by finite-cover empirical risk minimization](finite-cover-erm-validation.md)
- [An infinite-label separation of realizable and agnostic learning](infinite-label-realizable-agnostic-gap.md)

## Expansion

The infinite-label characterization still requires the discrete-learnability condition (Definition 6.3), the approximate triangle inequality and doubly bounded loss conditions (Definitions 6.4 and 7.1), and the two comparisons with agnostic learning. For bounded losses satisfying a $c$-approximate triangle inequality, establish both directions of Theorem 6.5, retaining the guarantee $c\,\mathrm{OPT}+\varepsilon$ rather than $\mathrm{OPT}+\varepsilon$. For doubly bounded losses, establish both directions of Theorem 7.2 with the additive guarantee, including the proper-learning variant. The converse must justify the existence of suitable discretizations and, for asymmetric losses, the orientation of the comparison it uses: Definition 6.2 places the discretized predictor in the first argument, while the reverse proof of Theorem 6.5 uses the original predictor in that argument. Finally, specify the conditions on losses that are only probably upper bounded under which finite-candidate validation and the polynomial sample comparison in Theorem 1.3 hold.

## Sources


- M. Hopkins, D. Kane, S. Lovett, and G. Mahajan, *Realizable learning is all you need*, TheoretiCS 3 (2024), Article 2 (conference version: COLT 2022, PMLR 178, 3015–3069), Theorem 1.2, Theorem 1.3, Theorem 5.3, and Proposition 6.1. <https://doi.org/10.46298/theoretics.24.2>
- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Algorithm 1, proof of Theorem 2.2, and Definition 6.2.

