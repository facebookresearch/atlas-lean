# Quadratic variation of continuous local martingales

Let $M$ be a real continuous local martingale with $M_0=0$ for a filtration satisfying the usual conditions. There is a unique (up to indistinguishability) continuous adapted nondecreasing process $\langle M\rangle$ starting at zero for which $M^2-\langle M\rangle$ is a local martingale. This process is the quadratic variation of $M$.

If $\mathbb E[\sup_{s\le T}M_s^2]<\infty$ for every finite $T$ (in particular, if $M$ is bounded), then $M^2-\langle M\rangle$ is a true martingale and $\mathbb E[M_T^2]=\mathbb E[\langle M\rangle_T]$ for every finite $T$.

For any two real continuous local martingales $M,N$ starting at zero for the same filtration, the covariation is

$$
\langle M,N\rangle=\tfrac14\bigl(\langle M+N\rangle-\langle M-N\rangle\bigr).
$$

It is the unique (up to indistinguishability) continuous adapted process of finite variation on compact intervals starting at zero for which $MN-\langle M,N\rangle$ is a local martingale.

## Proof

Stop $M$ at its first exit times $\tau_n=\inf\{t\ge0:|M_t|\ge n\}$. The dyadic squared-increment sums for each bounded stop give its bracket. These brackets agree up to the earlier exit time, so they paste to $\langle M\rangle$. Two candidates differ by a continuous local martingale of finite variation starting at zero, which must vanish.

Under the stated moment hypothesis the stopped values $M_{t\wedge\tau_n}$ converge in $L^1$ on each fixed time slice by domination, so $M$ is a true martingale bounded in $L^2$ on each finite horizon. The bracket integrability criterion then gives the compensated martingale and its expectation identity. For covariation, apply the square result to $M+N$ and $M-N$ and subtract, using $(M+N)^2-(M-N)^2=4MN$. The same finite-variation argument gives uniqueness.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)

## Proof depends on

- [The bracket of a bounded continuous martingale](bracket-of-a-bounded-continuous-martingale.md)
- [Pasting bounded brackets at exit times](pasting-bounded-brackets-at-exit-times.md)
- [A continuous local martingale of finite variation is constant](finite-variation-local-martingale-is-constant.md)
- [Integrability of the bracket on a finite horizon](bracket-integrability-on-a-finite-horizon.md)

## Sources

- M. Cornec and B. Milch, [*Quadratic Variation, Continued*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture24.pdf), Berkeley Stat 205B, Lecture 24 (2003), Theorem 24.2 and its proof, pp. 24-1–24-2 (covariation, polarization, and localization).
- D. Chua, [*Stochastic Calculus and Applications*, §2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), quadratic variation theorem and its proof (construction by dyadic sums and uniqueness).
- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), November 1, 2019, §6.3, Theorem 6.20 and Corollary 6.25 (square-integrable case).
