# Comparison for distributed-delay inequalities

Let $y,v,f:\mathbb R\to\mathbb R$ and $a_1,a_2,h,\tau,t_0,B\in\mathbb R$.
Assume $0\le a_2<a_1$, $h>0$ and $\tau>0$. Assume $f$ is nonnegative
and integrable on $[0,h]$, with $\int_0^h f(s)\,ds=1$. Assume $y$ is
continuous on $[t_0-h,\infty)$ and $y(t)\le B$ throughout that interval.

For every nonnegative integer $k$ and every $t\in(k\tau,(k+1)\tau)$ with
$t>t_0$, assume $y$ is differentiable at $t$ with derivative $v(t)$ and

$$
v(t)\le -a_1 y(t)+a_2\int_0^h f(s)y(t-s)\,ds.
$$

Then for every $\varepsilon>0$ there is a real $T$ such that
$y(t)\le\varepsilon$ for all $t\ge T$.

The general inequality comparison, including the case $a_2=0$, is derived here;
it is not Lemma 2 itself.

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007), 64870, Appendix, proof of Theorem 1 (the comparison (A.4)–(A.5) with Lemma 2).
