# Optimal noncontingent contracts with one-sided investment

In [hold-up with renegotiation](hold-up-with-ex-ante-investments-and-renegotiation.md), assume *complete contracting*, $S(a, \varepsilon) = \max_{x \in X}\sum_{i=1,2}v_i(x, a, \varepsilon)$, and *Condition S*: $X = [\underline x, \bar x] \subset \mathbb{R}$ and

$$
v_i(x, a, \varepsilon) = \bar v_i(a)x + \hat v_i(x, \varepsilon) + \tilde v_i(a, \varepsilon)
$$

with $\bar v_i$ differentiable, $\hat v_i$ continuous in $x$ and $a \mapsto \mathbb{E}_\varepsilon[\tilde v_i(a, \varepsilon)]$ differentiable. Suppose only party 1 invests, $A_1 \subset \mathbb{R}$, $\tilde v_2(a_1, \varepsilon)$ does not depend on $a_1$, the first-best investment

$$
a_1^\ast = \arg\max_{a_1}\mathbb{E}_\varepsilon[S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)]
$$

is unique and interior, $x^\ast(a_1^\ast, \varepsilon)$ is an ex post optimal trade measurable in $\varepsilon$, and *Condition C* holds: for each $i$, $\hat x \in X$ and $a_{-i}$,

$$
\mathbb{E}_\varepsilon[u_i(\hat x, \phi(a_i, a_{-i}), \varepsilon) + g_i(a_i, a_{-i}, \varepsilon)]
$$

is strictly concave in $a_i$, for the decomposition of Condition A that Condition S gives. With $\lambda_2\bar v_1'(a_1^\ast) - \lambda_1\bar v_2'(a_1^\ast) \ne 0$, let

$$
x^{\ast\ast} = \Big[1 + \frac{\bar v_2'(a_1^\ast)}{\lambda_2\bar v_1'(a_1^\ast) - \lambda_1\bar v_2'(a_1^\ast)}\Big]\mathbb{E}_\varepsilon[x^\ast(a_1^\ast, \varepsilon)].
$$

Then:

1. if $x^{\ast\ast} \in X$, the noncontingent contract prescribing the trade $x^{\ast\ast}$ sustains $a_1^\ast$; otherwise no contract sustains $a_1^\ast$;
2. if moreover

    $$
    \mathbb{E}_\varepsilon[S(a_1, \varepsilon) - \psi_1(a_1, \varepsilon)]
    $$

    is quasiconcave in $a_1$ and the sign of $\lambda_2\bar v_1'(a_1) - \lambda_1\bar v_2'(a_1)$ does not depend on $a_1$, then the noncontingent contract prescribing $\underline x$ if $x^{\ast\ast} < \underline x$ and $\bar x$ if $x^{\ast\ast} > \bar x$ is an optimal contract.

## Depends on

- [Hold-up with ex ante investments and renegotiation](hold-up-with-ex-ante-investments-and-renegotiation.md)

## Proof depends on

None.

## Sources

- I. Segal and M. D. Whinston, "The Mirrlees approach to mechanism design with renegotiation (with applications to hold-up and risk sharing)", *Econometrica* 70(1) (2002), 1–45: Section 3.1, Condition C, and Section 3.2, Condition S, the first-best investment (17)–(19), formula (21) and Proposition 6, with its proof in the Appendix. The page states that the denominator in $x^{\ast\ast}$ is nonzero and that the ex post optimal trade is measurable in the state, as the definition of $x^{\ast\ast}$ requires.
