# Empirical Bellman Loss

Let $M$ be a Markov decision process with state set $S$, finite action set $A$ and reward $R(s,a)$, let $\gamma\in\mathbb R$, let $D=\big((s_i,a_i),s_i'\big)_{i=1}^n$ be indexed data in $(S\times A)\times S$, let $f',f:S\times A\to\mathbb R$, and let $\pi$ be a stochastic policy. The empirical Bellman loss is

$$
\mathcal L(f',f,\pi;D)=\frac1n\sum_{i=1}^n\Big(f'(s_i,a_i)-R(s_i,a_i)-\gamma\sum_{a\in A}\pi(a\mid s_i')\,f(s_i',a)\Big)^2,
$$

which is $0$ when $n=0$.
