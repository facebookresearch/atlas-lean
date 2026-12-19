# Jewitt sufficient conditions for the first-order approach

Replacing the agent's incentive constraint by its first-order condition is valid under the monotone likelihood ratio property, convexity of the integrated distribution in effort, and a concavity condition on utility, without the convexity of the distribution function condition.

**Setting.** Effort $a\in[\underline{a},\overline{a}]$; output $x\in[\underline{x},\overline{x}]$ with density $f(x\mid a)>0$ and distribution $F(x\mid a)$, both twice continuously differentiable in $a$. The agent's utility is $u(s)-c(a)$ with $u$ strictly increasing, strictly concave and differentiable, and $c$ increasing, convex and differentiable. The risk-neutral principal earns $x-s(x)$. The relaxed program maximizes $\int(x-s(x))f(x\mid a)\,dx$ subject to participation and

$$
\int_{\underline{x}}^{\overline{x}}u(s(x))f_a(x\mid a)\,dx=c'(a).
$$

**Theorem (Jewitt 1988).** Suppose

1. For each effort $a$, the score $f_a(x\mid a)/f(x\mid a)$ is nondecreasing and concave in $x$. The displayed equality is used at interior effort choices; include the one-sided first-order inequalities at boundary efforts when comparing with the unrestricted original program;
2. $\int_{\underline{x}}^{y}F(x\mid a)\,dx$ is convex in $a$ for every $y$;
3. $\int x f(x\mid a)\,dx$ is nondecreasing and concave in $a$;
4. $\omega(z)=u\big((u')^{-1}(1/z)\big)$ is concave in $z>0$.

Then every solution of the relaxed program is incentive compatible, hence solves the original program. At such a solution, wherever $s(x)$ is interior,

$$
\frac{1}{u'(s(x))}=\lambda+\mu\frac{f_a(x\mid a)}{f(x\mid a)},\qquad\mu\ge0 .
$$

## Expansion

- Derive the pointwise condition and show the multiplier $\mu$ on the first-order constraint is nonnegative.
- Under MLRP and condition 4, $u(s(x))=\omega(\lambda+\mu f_a/f)$ is nondecreasing and concave in output.
- Integrate by parts twice and use conditions 2 and 3 to show the agent's expected utility is concave in effort.
- Concavity makes the first-order condition sufficient for the agent's optimum.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Jewitt (1988), Justifying the First-Order Approach to Principal-Agent Problems, Econometrica 56, 1177–1190](https://doi.org/10.2307/1911363)
