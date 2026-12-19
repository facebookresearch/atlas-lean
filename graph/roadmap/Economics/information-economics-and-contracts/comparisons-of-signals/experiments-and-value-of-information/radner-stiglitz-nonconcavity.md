# Radner–Stiglitz nonconcavity in the value of information

The marginal value of a small amount of information is zero, so the value of information cannot be concave whenever information is ever valuable, and the demand for information jumps.

**Setting.** Finite states $s$ with prior $\pi$, finite signals $y$, and an information structure $p(y\mid s;\theta)$ indexed by $\theta\ge0$, differentiable in $\theta$ at $0^+$, with $p(y\mid s;0)=p_0(y)>0$ for every signal $y$, independent of $s$. More generally an initially null signal can be allowed if $\partial_\theta p(y\mid s;0^+)=0$ for every state $s$. Actions lie in a compact set with continuous payoff $u(a,s)$, and the optimal action $a^*$ at the prior is unique. The value is

$$
V(\theta)=\sum_y\max_a\sum_s\pi_s\,p(y\mid s;\theta)\,u(a,s).
$$

**Theorem (Radner and Stiglitz 1984).** $V'(0^+)=0$. Consequently, if $V(\theta_1)>V(0)$ for some $\theta_1>0$, then $V$ is not concave on $[0,\theta_1]$, and for every price $c>0$ the point $\theta=0$ is a local maximum of $V(\theta)-c\theta$.

**Proof.** By the envelope theorem and uniqueness of $a^*$,

$$
V'(0^+)=\sum_s\pi_s\,u(a^*,s)\sum_y\partial_\theta p(y\mid s;0)=0,
$$

since $\sum_yp(y\mid s;\theta)=1$. A concave $V$ with $V'(0^+)=0$ is nonincreasing, contradicting $V(\theta_1)>V(0)$.

## Depends on

- [Signal on a finite state space](../signal.md)

## Proof depends on

None.

## Sources

- Radner, R. and Stiglitz, J. (1984). A Nonconcavity in the Value of Information. In M. Boyer and R. Kihlstrom (eds.), Bayesian Models in Economic Theory, North-Holland (original chapter).
- Review record of the volume containing the chapter: [Bayesian Models in Economic Theory, The Economic Journal 95 (1985), 224](https://doi.org/10.2307/2233492)
