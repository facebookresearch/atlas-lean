# Incentive-compatible persuasion mechanisms

In [persuasion of a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md), a persuasion mechanism $\pi$ is incentive compatible if and only if

1. $q_\pi$ is nonincreasing;
2. $U_\pi(r) = \int_r^1 q_\pi(s)\, ds$ for every $r \in [0, 1]$;
3. $U_\pi(0) = \mathbb{E}[\omega]$.

## Proof sketch

*Necessity.* Truth telling by types $r < \hat r$ gives

$$
-q_\pi(r)(\hat r - r) \le U_\pi(\hat r) - U_\pi(r) \le -q_\pi(\hat r)(\hat r - r),
$$

so $q_\pi$ is nonincreasing and $U_\pi$ has derivative $-q_\pi$ almost everywhere; integrating from $r$ to $1$ gives $U_\pi(1) - U_\pi(r) = -\int_r^1 q_\pi$. Type $1$ can secure his largest attainable utility $0$ by never acting, and type $0$ can secure his largest attainable utility $\mathbb{E}[\omega]$ by always acting, so $U_\pi(1) = 0$ and $U_\pi(0) = \mathbb{E}[\omega]$.

*Sufficiency.* By 1 and 2, $U_\pi(r, \hat r, 0, 1) = U_\pi(\hat r) + q_\pi(\hat r)(\hat r - r)$ is single-peaked in $\hat r$ with peak at $\hat r = r$, which gives the truthful and obedient comparisons. Reporting $1$ and $0$ gives

$$
U_\pi(r) \ge U_\pi(1) + q_\pi(1)(1 - r) \ge 0 = U_\pi(r, \hat r, 0, 0)
$$

and

$$
U_\pi(r) \ge U_\pi(0) - q_\pi(0) r \ge \mathbb{E}[\omega] - r = U_\pi(r, \hat r, 1, 1).
$$

Finally

$$
U_\pi(r, \hat r, 1, 0) = \mathbb{E}[\omega] - r - U_\pi(r, \hat r, 0, 1),
$$

and single-peakedness bounds it by

$$
\mathbb{E}[\omega] - r - \min\{U_\pi(r, 0, 0, 1), U_\pi(r, 1, 0, 1)\} \le \max\{0, \mathbb{E}[\omega] - r\} \le U_\pi(r).
$$

## Depends on

- [Persuasion mechanisms for a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md)

## Proof depends on

None: the proof uses only the definitions.

## Sources

- A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, "Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964, <https://doi.org/10.3982/ECTA13251>: Section 2.2, Lemma 1, with its proof in the Appendix. Read in the published version.
