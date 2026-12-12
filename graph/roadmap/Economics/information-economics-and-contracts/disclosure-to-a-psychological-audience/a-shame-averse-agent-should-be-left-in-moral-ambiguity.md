# A shame-averse agent should be left in moral ambiguity

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta$ and $A$ be finite and let

$$
u(a, \theta, \nu) = u_S(a, \theta) - g\Big(a, \max_{b \in A} \mathbb{E}_{\hat\theta \sim \nu}\big[u_N(b, \hat\theta)\big]\Big)
$$

for classical utilities $u_S, u_N : A \times \Theta \to \mathbb{R}$ and a function $g$ that is increasing and concave in its second argument. Then some optimal policy $p$ is such that, for $p$-almost every $\nu$, for every $q \in \mathcal R(\nu)$ and every $\nu' \ne \nu$ in the support of $q$,

$$
\arg\max_b \mathbb{E}_{\nu'} u_N(b, \theta) \not\supseteq \arg\max_b \mathbb{E}_\nu u_N(b, \theta).
$$

## Proof sketch

Let $C_b = \{\nu : b \in \arg\max_{b'} \mathbb{E}_\nu u_N(b', \theta)\}$. On $C_b$ the inner maximum is the affine function $\mathbb{E}_\nu u_N(b, \theta)$, so $g(a, \cdot)$ of it is concave and $u(a, \cdot)$ is convex there for every $a$; the sets $C_b$ are closed and convex, so they form a $u(a, \cdot)$-cover for every $a$, hence a $U$-cover by the reduction part of [the method of posterior covers](method-of-posterior-covers.md). They are the cover defined by the minimum of the affine functions $f_b(\nu) = -\mathbb{E}_\nu u_N(b, \theta)$, so the argument of [the tempted-agent result](a-tempted-agent-should-not-know-what-he-is-missing.md), with $u_N$ in place of $u_T$ and [the characterization of outer points](outer-points-of-a-cover-by-a-minimum-of-affine-functions.md), gives the conclusion from the optimal-support part.

The proof uses the optimal-support part of [the method of posterior covers](method-of-posterior-covers.md), linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)
- [Outer points of the cover defined by a minimum of affine functions](outer-points-of-a-cover-by-a-minimum-of-affine-functions.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix A, model (e) (after Dillenberger and Sadowski) and prescription (e) with footnote 21, which the source relates to Proposition 2; this page states the hypotheses its argument uses. Read in the published version.
