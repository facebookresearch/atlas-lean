
# Initial wealth has a Pareto tail under i.i.d. returns

In the [intergenerational wealth recursion with random returns](intergenerational-wealth-recursion-with-random-returns.md), let the pairs $(r_n, y_n)$ be independent and identically distributed, taking finitely many values, each with positive probability, so that $(\alpha_n, \beta_n)$ are independent and identically distributed with finitely many values, and $\alpha > 0$ and $\beta > 0$. Suppose:

- $\mathbb E[\alpha] < 1$ and $\mathbb P(\alpha > 1) > 0$;
- $\mathbb P(\alpha x + \beta = x \mid \alpha) < 1$ for every $x \ge 0$, and the logarithms of the values of $\alpha$ are not all integral multiples of one number.

Let $\mu$ be the positive root of $\mathbb E[\alpha^\mu] = 1$, which exists, is unique and exceeds $1$ by [the tail exponent equation](the-tail-exponent-equation-has-a-unique-positive-root.md). Then the recursion has a unique stationary law, and a random variable $W$ with this law satisfies

$$\mathbb P(W > x) \sim k\, x^{-\mu} \quad (x \to \infty)$$

for some constant $k \in (0, \infty)$.

## Depends on

- [Intergenerational wealth recursion with random returns](intergenerational-wealth-recursion-with-random-returns.md)
- [The tail exponent equation has a unique positive root](the-tail-exponent-equation-has-a-unique-positive-root.md)

## Proof depends on

- [Asymptotically linear random recursions have Pareto tails](../../../../Probability/markov-chains/autoregressive-processes/heavy-tails-of-iterated-random-lipschitz-maps/asymptotically-linear-random-recursions-have-pareto-tails.md): a proof prerequisite, applied to the affine maps $\psi_\theta(x) = \alpha x + \beta$ on $\mathbb R$ with $\theta = (\alpha, \beta)$, $M_\theta = \alpha$, $N_\theta = \beta$ and $K$ trivial.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the stationary law is shown to exist and be unique, as the law of $\sum_{k \ge 0} \beta_k \prod_{j < k} \alpha_j$, which converges almost surely because $\mathbb E[\log \alpha] \le \log \mathbb E[\alpha] < 0$; this also gives the standing assumptions of the cited page, with Lipschitz constant $\alpha$ (proof obligation);
- hypotheses (H1)–(H7) of the cited page are checked: (H1) and (H2) hold with $\bar\psi_\theta(x) = \alpha x$ and $|\psi_\theta(x) - \alpha x| = \beta$; (H3) holds because the logarithms of the values of $\alpha$ take both signs and are not all integral multiples of one number, so the closed semigroup they generate is $\mathbb R$; (H4) is the same non-lattice condition; (H5) holds with $\alpha = \mu$ since all moments are finite; (H6) and (H7) hold because $\alpha$ and $\beta$ take finitely many values (proof obligation);
- the cited page gives

    $$\lim_{t \to \infty} t^\mu\, \mathbb P(W > t) = \mathbb E\bigl((\alpha W + \beta)^\mu - (\alpha W)^\mu\bigr)/(\mu\, m_\mu),$$

    which is finite and, since $\beta > 0$ and $m_\mu > 0$, positive (proof obligation).

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 3.1, Theorem 1 with (2), and the remark after it that in the i.i.d. case the condition reduces to $\mathbb E[\alpha^\mu] = 1$; Assumptions 2 and 3, Lemma A.1, the regularity conditions and footnote 57 in Appendix B. This page states the case of independent and identically distributed returns and earnings with finitely many values, an instance of Theorem 1. The Markov case is a planned statement of this card.
