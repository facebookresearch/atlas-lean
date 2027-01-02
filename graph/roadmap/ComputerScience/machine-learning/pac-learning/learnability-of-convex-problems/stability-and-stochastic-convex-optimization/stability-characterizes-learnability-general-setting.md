# Stability characterizes learnability in the general learning setting

In Vapnik's general learning setting, a problem is learnable exactly when some asymptotic empirical risk minimizer is on-average replace-one stable, so stability, not uniform convergence, characterizes learnability.

Let $\mathcal{H}$ be a hypothesis set, $\mathcal{Z}$ an instance space and $f : \mathcal{H} \times \mathcal{Z} \to [0, B]$ a measurable loss, $B > 0$. For a distribution $\mathcal{D}$ on $\mathcal{Z}$ let $F(h) = \mathbb{E}_{z \sim \mathcal{D}} f(h, z)$, $F^\star = \inf_{h} F(h)$, and for a sample $S = (z_1, \dots, z_n)$, always i.i.d. from $\mathcal{D}$ below, let $F_S(h) = \frac{1}{n}\sum_i f(h, z_i)$. A learning rule $A$ maps samples to hypotheses. It is
(a) consistent (learns the problem) with rate $\epsilon_{\mathrm{cons}}(n)$ if $\mathbb{E}_{S}[F(A(S)) - F^\star] \le \epsilon_{\mathrm{cons}}(n)$ for every $\mathcal{D}$, with $\epsilon_{\mathrm{cons}}(n) \to 0$;
(b) an asymptotic empirical risk minimizer (AERM) with rate $\epsilon_{\mathrm{erm}}(n) \to 0$ if $\mathbb{E}_S[F_S(A(S)) - \inf_h F_S(h)] \le \epsilon_{\mathrm{erm}}(n)$ for every $\mathcal{D}$;
(c) on-average replace-one stable, here in the sense of absolute differences (the definition linked below bounds only the signed mean), with rate $\epsilon_{\mathrm{stable}}(n) \to 0$ if, for $S^{(i)}$ obtained from $S$ by replacing $z_i$ by an independent $z_i'$ drawn from $\mathcal{D}$, a randomized rule using the same internal randomness on both samples, $\frac{1}{n}\sum_{i} \mathbb{E}\,|f(A(S^{(i)}), z_i) - f(A(S), z_i)| \le \epsilon_{\mathrm{stable}}(n)$ for every $\mathcal{D}$.

**Theorem (Shalev-Shwartz-Shamir-Srebro-Sridharan).** A learning problem $(\mathcal{H}, \mathcal{Z}, f)$ is learnable if and only if there exists a learning rule that is simultaneously an AERM and on-average replace-one stable (uniformly over distributions). Moreover every consistent and stable AERM has $\mathbb{E}[F(A(S)) - F^\star] \le \epsilon_{\mathrm{erm}}(n) + \epsilon_{\mathrm{stable}}(n)$, and from any consistent rule one can build an always-AERM that is stable with rates polynomially related to $\epsilon_{\mathrm{cons}}$.

## Expansion

Sufficiency is the identity $\mathbb{E}[F(A(S)) - F_S(A(S))] = \frac{1}{n}\sum_i \mathbb{E}[f(A(S^{(i)}), z_i) - f(A(S), z_i)]$, so stability bounds the expected generalization gap and the AERM property bounds the empirical sub-optimality. For necessity, run a consistent rule on a subsample of size $o(n)$: a given sample point is rarely in the subsample, so the resulting rule is stable on average, and it generalizes because its output is independent of the other points. That it is an AERM, or can be made one, needs the separate argument of the source; stability cannot be inferred after an arbitrary selection among candidates by empirical risk. A good expansion adds pages for the general learning setting, AERM, on-average replace-one stability, and the subsampling construction.

## Depends on

- [On-average replace-one stability](../../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)
- [Convex-Lipschitz-bounded and convex-smooth-bounded learning problems](../convex-lipschitz-bounded-and-convex-smooth-bounded-learning.md)

## Proof depends on

- [On-average replace-one stability](../../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)
- [Uniform stability implies high-probability generalization](../../../generalization-bounds-and-concentration/algorithmic-stability/uniform-stability-implies-high-probability-generalization.md)

## Sources

- Shai Shalev-Shwartz, Ohad Shamir, Nathan Srebro, Karthik Sridharan, *Learnability, stability and uniform convergence*, Journal of Machine Learning Research 11 (2010), Theorems 7 and 9 and Section 5 (stability characterization of learnability in the general setting). [https://www.jmlr.org/papers/v11/shalev-shwartz10a.html](https://www.jmlr.org/papers/v11/shalev-shwartz10a.html)
