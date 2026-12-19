# Expected-utility income tax evasion problem

A taxpayer who knows true income chooses how much to declare, trading the tax saved on undeclared income against the chance of an audit that imposes a penalty on undeclared income; evasion is a risky portfolio choice under expected utility.

**Setting.** True income is $W>0$, the tax rate is $\theta$, the audit probability is $p$ and the penalty rate on undeclared income is $\pi$, with

$$
0<\theta<\pi<1,\qquad 0<p<1.
$$

The utility $U:(0,\infty)\to\mathbb R$ is twice continuously differentiable with $U'>0$ and $U''<0$; its absolute risk aversion is $R_A(z)=-U''(z)/U'(z)$.

**Definition (Tax evasion problem).** The taxpayer declares $X\in[0,W]$. Income is $Y=W-\theta X$ if not audited and $Z=W-\theta X-\pi(W-X)$ if audited; both are positive because $\theta,\pi<1$. The taxpayer maximizes

$$
E(X)=(1-p)\,U(W-\theta X)+p\,U\big(W-\theta X-\pi(W-X)\big)
$$

over $X\in[0,W]$. Since $E$ is strictly concave, the maximizer $X^*$ is unique. It is interior, $0<X^*<W$, exactly when

$$
p\pi<\theta\qquad\text{and}\qquad p(\pi-\theta)\,U'\big((1-\pi)W\big)>(1-p)\,\theta\,U'(W),
$$

and then it is characterized by $-\theta(1-p)U'(Y)+(\pi-\theta)pU'(Z)=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Allingham and Sandmo (1972), Income tax evasion: a theoretical analysis, Journal of Public Economics: [doi:10.1016/0047-2727(72)90010-2](https://doi.org/10.1016/0047-2727(72)90010-2)
