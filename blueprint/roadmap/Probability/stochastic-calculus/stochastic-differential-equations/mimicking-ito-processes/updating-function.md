# Updating function

Let $E$ be a closed subset of a complete separable metric space, and $C_E$ the space of continuous functions $[0, \infty) \to E$ with
the topology of uniform convergence on compact sets. Define the *shift* $\Theta : C_E \times \mathbb{R} \to C_E$, $\Theta(x, t) = x((t + \cdot)^{+})$, and
the *stopping operator* $\nabla : C_E \times [0, \infty) \to C_E$, $\nabla(x, t) = x(\cdot \wedge t)$; for $E = \mathbb{R}^d$ write $C^d$, let $C^d_0$ be the paths
with $x(0) = 0$, and define the *difference operator* $\Delta : C^d \times [0, \infty) \to C^d_0$, $\Delta(x, t) = x(t + \cdot) - x(t)$. Let
$\Omega_{E,d} = E \times C^d_0$ with the product topology.

A map $\Phi : \Omega_{E,d} \to C_E$ is an *updating function* if for all $e \in E$, $x \in C^d_0$ and $t \ge 0$:

1. $\Phi_0(e, x) = e$;
2. $\Phi_t(e, x) = \Phi_t(e, \nabla(x, t))$;
3. $\Theta(\Phi(e, x), t) = \Phi(\Phi_t(e, x), \Delta(x, t))$.

Examples: $E = \mathbb{R}^d$ and $\Phi(e, x) = e + x$ (the process itself); $E = \mathbb{R}^2$, $d = 1$ and
$\Phi_t(e_1, e_2; x) = (e_1 + x(t), e_2 + \int_0^t(e_1 + x(s))\,ds)$ (integral to date); $E = \{(e_1, e_2) \in \mathbb{R}^2 : e_1 \le e_2\}$, $d = 1$ and
$\Phi_t(e_1, e_2; x)$ $= (e_1 + x(t), e_2 \vee \max_{0 \le s \le t}(e_1 + x(s)))$ (maximum to date).

## Depends on

None. Every notion the statement uses is defined on this page.

## Proof depends on

None. Each example satisfies 1–3 by substitution: property 2 holds because $\Phi_t$ depends on $x$ only through $x(s)$, $s \le t$; property 3 holds because $e + x(t + s) = (e + x(t)) + (x(t + s) - x(t))$, $\int_0^{t+s} = \int_0^t + \int_t^{t+s}$, and $\max_{[0, t+s]} = \max_{[0,t]} \vee \max_{[t, t+s]}$.

## Sources

- G. Brunick and S. Shreve, "Mimicking an Itô process by a solution of a stochastic differential equation", *The Annals of Applied Probability* 23(4):1584–1628, 2013, <https://doi.org/10.1214/12-aap881>, Section 3: the operators $\Theta$, $\nabla$, $\Delta$ and the space $\Omega_{E,d}$, Definition 3.1 with (3.2)–(3.4), and Examples 3.2–3.4, which the source calls easy to check; the check that each example satisfies 1–3 is a direct computation with the three operators.
