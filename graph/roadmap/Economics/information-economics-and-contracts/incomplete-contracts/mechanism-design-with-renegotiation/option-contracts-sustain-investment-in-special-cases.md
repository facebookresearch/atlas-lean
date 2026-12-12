# Option contracts sustain investment in special cases

In [hold-up with renegotiation](hold-up-with-ex-ante-investments-and-renegotiation.md):

1. under complete contracting ($S(a, \varepsilon) = \max_x \sum_i v_i(x, a, \varepsilon)$), if only party 1 invests, $v_2(x, a, \varepsilon) = v_2(x)$ depends on $x$ only and

    $$
    \mathbb{E}_\varepsilon[S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)]
    $$

    exists for every $a_1$, then every first-best investment

    $$
    a_1^\ast \in \arg\max_{a_1}\mathbb{E}_\varepsilon[S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)]
    $$

    is sustained by the party 1 option contract in which party 1 chooses $x$ and the transfers are $t_1(x) = -t_2(x) = v_2(x)$;

2. under Condition AA, with $X = [\underline x, \bar x] \subset \mathbb{R}$, SCP$_i$ for $i = 1$ or $2$ on $X \times [\underline\theta, \bar\theta]$, and the conditional distribution function $F(\theta \mid \phi)$ of $\theta(\phi, \varepsilon)$ with support $[\underline\theta, \bar\theta]$ and derivative $F_\phi$ uniformly bounded for $\phi$ near $\phi^0 = \phi(a^0)$, if $F_\phi(\theta \mid \phi^0)$ changes sign at most once in $\theta$ and some contract sustains $a^0$ in the interior of $A$, then some option contract implements a utility mapping satisfying the first-order conditions (14);
3. if only party 1 invests and the $v_i$ are continuous and do not depend on $\varepsilon$, every investment sustained by a contract is sustained by a party 2 option contract.

## Proof

For 1, here a contract *sustains* $a_1^0$ if, with equilibrium play of the mechanism after each $(a_1, \varepsilon)$, party 1's expected payoff exists and is maximal at $a_1^0$. Under the option contract, after $(a_1, \varepsilon)$ a choice $x$ gives party 2 the payoff

$$
v_2(x) + t_2(x) + \lambda_2[S(a_1, \varepsilon) - v_1(x, a_1, \varepsilon) - v_2(x)] = \lambda_2[S(a_1, \varepsilon) - v_1(x, a_1, \varepsilon) - v_2(x)] \ge 0,
$$

and party 1 the payoff $S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)$ minus party 2's. Party 1 therefore chooses an ex post optimal $x$, which exists because $X$ is compact and the $v_i$ are continuous in $x$, reducing party 2's payoff to $0$ and obtaining $S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)$. So party 1's expected payoff from $a_1$ is

$$
\mathbb{E}_\varepsilon[S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)],
$$

which a first-best $a_1^\ast$ maximizes. The proof above covers item 1.

## Depends on

- [Hold-up with ex ante investments and renegotiation](hold-up-with-ex-ante-investments-and-renegotiation.md)

## Proof depends on

None.

## Sources

- I. Segal and M. D. Whinston, "The Mirrlees approach to mechanism design with renegotiation (with applications to hold-up and risk sharing)", *Econometrica* 70(1) (2002), 1–45: Section 3.3, Propositions 7, 8 and 9. Item 1 follows the source's proof; the existence of the expected payoff is stated as the definition of sustained investment requires.
