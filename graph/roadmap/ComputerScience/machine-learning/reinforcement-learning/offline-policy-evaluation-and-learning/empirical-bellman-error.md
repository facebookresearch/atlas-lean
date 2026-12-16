# Empirical Bellman Error

Let $\mathcal F$ be a finite nonempty set of functions $S\times A\to\mathbb R$, and let $M$, $\gamma$, $D$ and $\pi$ be as for the [empirical Bellman loss](empirical-bellman-loss.md) $\mathcal L$. The empirical Bellman error of a function $f:S\times A\to\mathbb R$ is

$$
\mathcal E(f,\pi;D)=\mathcal L(f,f,\pi;D)-\min_{f'\in\mathcal F}\mathcal L(f',f,\pi;D).
$$
