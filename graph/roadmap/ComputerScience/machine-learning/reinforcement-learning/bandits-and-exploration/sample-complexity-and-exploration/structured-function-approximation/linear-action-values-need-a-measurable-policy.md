# Linearity of action values needs a measurable policy

There are a [linear MDP](linear-mdp.md) and a policy that is not measurable at one step for which the action values are not defined, and are not linear in the features under the convention that a function that is
not integrable integrates to $0$.

Take $\mathcal{S} = \mathbb{R}$ with its Borel sets, two actions $a$ and $b$, $H = 2$, the features $\phi(x, a) = e_1$ for all $x$, $\phi(x, b) = e_2$ for $x \ne 2$ and $\phi(2, b) = (1/2, 1/2)$, the reward vectors
$\theta_1 = 0$ and $\theta_2 = e_1$, and the kernels $\mathbb{P}_h(\cdot \mid x, a') = \phi_1(x, a')\, \delta_0 + \phi_2(x, a')\, U[0, 1]$ for $h = 1, 2$, where $U[0, 1]$ is the uniform law on $[0, 1]$. Let $N \subseteq [0, 1)$ be a set with $0 \in N$
that is not Lebesgue measurable, and let $\pi$ play $a$ at step $1$, and at step $2$ play $a$ on $N$ and $b$ elsewhere. Then:

1. this is a linear MDP, and $V^\pi_2(y) = r_2(y, \pi(y, 2))$ is the indicator of $N$ on $\mathbb{R} \setminus \{2\}$;
2. $\int V^\pi_2\, d\mathbb{P}_1(\cdot \mid x, a')$ is not defined when $\phi_2(x, a') > 0$, so $Q^\pi_1 = r_1 + \mathbb{P}_1 V^\pi_2$ is not defined there;
3. with the convention that such an integral is $0$, $Q^\pi_1$ takes the values $1$, $0$ and $0$ at pairs with the features $e_1$, $e_2$ and $(1/2, 1/2)$, which no linear function of $\phi$ does.

## Depends on

- [Linear MDP](linear-mdp.md)

## Proof depends on

- [Features in the probability simplex give linear MDPs](../is-linear-mdp-of-simplex.md), for item 1
- [Vitali's theorem](../../../../../../MeasureTheory/measures/vitali-set/vitali-nonmeasurable.md), for the set $N$

## Expansion

A good expansion adds the case of a randomized policy whose action probabilities are not measurable.

## Sources

- The example is derived here.
