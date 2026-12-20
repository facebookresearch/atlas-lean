# Minimum of the conditional generalized hinge risk

Let $0<d\le 1/2$, $a=(1-d)/d$ and $p\in[0,1]$. For the generalized hinge loss $\phi_d$,
the conditional risk $C_p(z)=p\phi_d(z)+(1-p)\phi_d(-z)$ at a real score $z$ satisfies

$$
C_p(z)=
\begin{cases}
p(1-az) & z\le -1,\\
1+(1-p/d)z & -1\le z\le 0,\\
1+((1-p)/d-1)z & 0\le z\le 1,\\
(1-p)(1+az) & z\ge 1.
\end{cases}
$$

Its infimum $H(p)=\inf_{z\in\mathbb R}C_p(z)$ is $\min\{p,d,1-p\}/d$. One minimizer is

$$
z_d^*(p)=
\begin{cases}
-1 & p<d,\\
0 & d\le p\le 1-d,\\
1 & p>1-d.
\end{cases}
$$

The minimum is attained on all of $(-\infty,-1]$ at $p=0$ and on all of $[1,\infty)$ at $p=1$.
At $p=d$ every score in $[-1,0]$ minimizes the risk, and at $p=1-d$ every score in $[0,1]$ does.
Both intervals apply when $p=d=1/2$.

## Depends on

- [Generalized hinge loss for classification with rejection](generalized-hinge-loss.md)
- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)

## Proof depends on

None.

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §2, (3) and the proof of Proposition 1, pp. 1825–1826 (four affine pieces, their constant cases and the minimum); p. 1827, definition of $H$.
