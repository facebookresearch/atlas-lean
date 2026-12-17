# Invariance equation semiconjugates the flow near an equilibrium to a linear flow

A chart $P$ that solves the invariance equation $DP(\theta)\Lambda\theta = g(P(\theta))$ on a polydisc, with $P(0)$ an equilibrium, carries the linear flow $\theta \mapsto e^{\Lambda t}\theta$ to the flow of $\dot u = g(u)$, so every point of its image converges to the equilibrium.

Let $n, d \ge 1$, let $\Omega \subseteq \mathbb{C}^n$ be open and let $g : \Omega \to \mathbb{C}^n$ be holomorphic, with $g(p) = 0$ for some $p \in \Omega$. Let $\lambda_1, \dots, \lambda_d \in \mathbb{C}$ satisfy $\operatorname{Re} \lambda_i < 0$ for every $i$, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$, let $\nu = (\nu_1, \dots, \nu_d)$ with every $\nu_i > 0$, and let

$$B_\nu = \{\theta \in \mathbb{C}^d : |\theta_i| \le \nu_i \text{ for } i = 1, \dots, d\}$$

be the closed polydisc. Let $P$ be holomorphic on an open neighbourhood of $B_\nu$ in $\mathbb{C}^d$, with $P(B_\nu) \subseteq \Omega$, $P(0) = p$, and

$$DP(\theta)\, \Lambda \theta = g(P(\theta)) \qquad \text{for every } \theta \in B_\nu .$$

Then for every $\theta \in B_\nu$ the solution $u$ of $\dot u = g(u)$ with $u(0) = P(\theta)$, taken with real time $t$, exists for all $t \ge 0$, stays in $\Omega$, and is

$$u(t) = P\big(e^{\Lambda t}\theta\big), \qquad t \ge 0,$$

where $e^{\Lambda t}\theta = (e^{\lambda_1 t}\theta_1, \dots, e^{\lambda_d t}\theta_d)$ stays in $B_\nu$. Consequently $u(t) \in P(B_\nu)$ for all $t \ge 0$ and $u(t) \to p$ as $t \to \infty$: every point of $P(B_\nu)$ lies in the stable set of $p$, the set of initial conditions whose forward solution exists for all $t \ge 0$ and converges to $p$.

This is a semiconjugacy: no injectivity or immersion property of $P$ is assumed, and the constant map $P \equiv p$ satisfies the hypotheses. The statement makes no assumption on resonances among the $\lambda_i$.

## Depends on

- [Stable set of a point](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/stable-set.md): the initial points of forward solutions on $[0, \infty)$ that converge to $p$, here for the vector field $g$ on $\Omega$ with solutions confined to $\Omega$.

## Proof depends on

- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the derivative of $t \mapsto P(e^{\Lambda t}\theta)$ is $DP(e^{\Lambda t}\theta)\,\Lambda e^{\Lambda t}\theta$.
- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): uniqueness of solutions of $\dot u = g(u)$, with $\mathbb{C}^n$ identified with $\mathbb{R}^{2n}$ and $g$ locally Lipschitz because it is holomorphic.

## Sources

- J. B. van den Berg, J. D. Mireles James and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26(4) (2016), 1055–1095, §2.1, the polydisc (6) and the invariance equation (8); §2.5, Lemma 2.6 with its proof, stated there for a general model vector field $h$ whose flow keeps the chosen points in $B_\nu$, and Lemma 2.7(a), here applied with the diagonal model $h(\theta) = \Lambda\theta$ of (15), for which $\ell(\hat\nu) = \hat\nu$; section, lemma and equation numbers as in the authors' manuscript dated 2 June 2015. The source takes $g$ analytic on a real domain, extended holomorphically near $p$.
