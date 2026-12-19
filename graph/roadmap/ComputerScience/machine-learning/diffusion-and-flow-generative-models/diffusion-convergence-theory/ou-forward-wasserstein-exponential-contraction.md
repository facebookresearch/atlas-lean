# Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup

Let $d \ge 1$ be an integer and let $\gamma^d = \mathcal N(0,I_d)$ be the standard Gaussian law on
$\mathbb R^d$. For a Borel probability law $p$ on this space and $t \ge 0$, write $pP_t$ for the
forward Ornstein–Uhlenbeck marginal with drift $-x$ and noise coefficient $\sqrt{2}$. This is the law of

$$
e^{-t}X_0 + \sqrt{1-e^{-2t}}\,Z,
$$

where $X_0$ has law $p$ and $Z$ has law $\gamma^d$ independently of $X_0$. Write $W_2$ for the
Wasserstein distance of order two, the square root of the infimum of the expected squared Euclidean
distance over all couplings of the two laws.

For any two such laws $p,q$ with finite second moments and every $t \ge 0$,

$$
W_2(pP_t,qP_t) \le e^{-t} W_2(p,q).
$$

For any Borel probability law $p$, without a moment assumption, $pP_t=p$ for every $t \ge 0$ if
and only if $p=\gamma^d$.

For every $p$ with finite second moment and every $t \ge 0$,

$$
W_2(pP_t,\gamma^d) \le e^{-t} W_2(p,\gamma^d)
\le e^{-t}\sqrt{\int_{\mathbb R^d} \|x\|_2^2\,dp(x)+d}.
$$

## Sources

- [P. Monmarché, *Wasserstein contraction and Poincaré inequalities for elliptic diffusions with high diffusivity* (Ann. Henri Lebesgue 6, 2023, §1, (1.1), (1.2) and the discussion of (1.5), pp. 942–943)](<https://ahl.centre-mersenne.org/item/10.5802/ahl.182.pdf>), for the contraction with drift $b(x)=-x$, temperature one and curvature one.
- [A. Eberle, *Reflection couplings and contraction rates for diffusions* (arXiv:1305.1233v4, §1, pp. 2–3)](<https://arxiv.org/pdf/1305.1233v4>), for synchronous coupling and Wasserstein contraction for strictly convex potentials. [Probab. Theory Relat. Fields 166 (2016)](https://doi.org/10.1007/s00440-015-0673-1) (not read; unverified).
- [A. Lunardi and D. Pallara, *Ornstein-Uhlenbeck semigroups in infinite dimension* (arXiv:2005.09499v1, §2, (2.1) and the next sentence, p. 5)](<https://arxiv.org/pdf/2005.09499v1>), for the marginal formula and uniqueness of the invariant law. [Phil. Trans. R. Soc. A 378 (2020)](https://doi.org/10.1098/rsta.2019.0620) (not read; unverified).
- [S. Chen et al., *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions* (ICLR 2023, §2.1, (1) and the forward process discussion, p. 4)](<https://par.nsf.gov/servlets/purl/10502932>), for the normalization, stationarity and exponential $W_2$ mixing. None of these passages gives the final independent coupling bound in terms of the second moment.
- For OU contraction, D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, [Springer (2014)](https://doi.org/10.1007/978-3-319-00227-9), §1.16 and Chapter 9 (not read; unverified).
