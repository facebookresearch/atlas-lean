# Solutions of initial value problems with a $C^k$ right-hand side are $C^{k+1}$

Let $U \subseteq \mathbb{R}^{n+1}$ be open, let $k \ge 1$, let $f : U \to \mathbb{R}^n$ be $k$ times continuously differentiable, and let $(t_0, x_0) \in U$. Such an $f$ is locally Lipschitz continuous in its second argument, uniformly with respect to the first, so the [Picard–Lindelöf theorem](picard-lindelof-theorem.md) gives a local solution $x$ of $\dot x = f(t, x)$, $x(t_0) = x_0$ on an interval $I$ around $t_0$. This solution $x$ is $k + 1$ times continuously differentiable on $I$.

## Depends on

- [Picard–Lindelöf theorem with an explicit existence interval](picard-lindelof-theorem.md): the local solution $x$ on $I$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.2, Lemma 2.3 and the remark before it that a $C^1$ right-hand side satisfies the hypothesis of Theorem 2.2, p. 38 of that copy.
