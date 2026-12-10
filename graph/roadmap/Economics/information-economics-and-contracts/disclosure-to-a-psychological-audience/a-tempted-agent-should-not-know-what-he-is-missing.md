# A tempted agent should not know what he is missing

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta$ and $A$ be finite and let the agent be tempted in the sense of Gul and Pesendorfer: for classical utilities $u_R, u_T : A \times \Theta \to \mathbb{R}$,

$$
u(a, \theta, \nu) = u_R(a, \theta) - \max_{b \in A} \mathbb{E}_{\hat\theta \sim \nu}\big[ u_T(b, \hat\theta) - u_T(a, \hat\theta) \big] .
$$

The agent *does not know what he is missing* at a belief $\nu$ if for every $q \in \mathcal R(\nu)$ and every $\nu' \ne \nu$ in the support of $q$,

$$
\arg\max_{b \in A} \mathbb{E}_{\theta \sim \nu'}\big[u_T(b, \theta)\big] \not\supseteq \arg\max_{b \in A} \mathbb{E}_{\theta \sim \nu}\big[u_T(b, \theta)\big] .
$$

Then some optimal policy $p$ is such that, for $p$-almost every $\nu$, the agent does not know what he is missing at $\nu$.

## Proof sketch

The reduced preferences are

$$
u(a, \nu) = u_P(\nu) + \mathbb{E}_\nu[u_R(a, \theta) + u_T(a, \theta)]
$$

with $u_P(\nu) = \min_{b \in A} f_b(\nu)$ and $f_b(\nu) = -\mathbb{E}_\nu u_T(b, \theta)$, a minimum of finitely many affine functions, which are continuous because $\Theta$ is finite. By the concrete-derivation part of [the method of posterior covers](method-of-posterior-covers.md) the sets $C_b = \{\nu : b \in \arg\max_{b'} \mathbb{E}_\nu u_T(b', \theta)\}$ form a $u_P$-cover, and by the reduction part they form a $U$-cover. By the optimal-support part, some optimal policy $p$ is supported on the outer points of this cover, and by [the characterization of outer points](outer-points-of-a-cover-by-a-minimum-of-affine-functions.md) every $\nu^*$ in its support satisfies $S(\nu^*) = \{\nu^*\}$. If $q \in \mathcal R(\nu^*)$ and $\nu' \ne \nu^*$ lies in the support of $q$, then $\operatorname{supp}(\nu') \subseteq \operatorname{supp}(\nu^*)$, so $\nu' \notin S(\nu^*)$ means that some $b \in \arg\max_{b'} \mathbb{E}_{\nu^*} u_T(b', \theta)$ has $f_b(\nu') \ne u_P(\nu')$, that is, $b$ is not a maximizer at $\nu'$.

The proof uses the optimal-support part of [the method of posterior covers](method-of-posterior-covers.md), linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)
- [Outer points of the cover defined by a minimum of affine functions](outer-points-of-a-cover-by-a-minimum-of-affine-functions.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section IV, the temptation model, the reduced form (1), condition (2) and Proposition 2, with its proof in Appendix C. This page assumes $\Theta$ finite, as Lemma 4, which the proof uses, does. Read in the published version.
