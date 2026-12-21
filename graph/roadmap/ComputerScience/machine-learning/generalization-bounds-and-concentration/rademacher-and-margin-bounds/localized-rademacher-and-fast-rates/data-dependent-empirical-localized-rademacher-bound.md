# Data-dependent empirical localized Rademacher complexity bound

For $[-1, 1]$-valued function classes satisfying $P f^2 \le B \, P f$, replacing population $L^2(P)$ slices with empirical $L^2(P_n)$ slices yields a data-dependent fixed point $\hat{r}^*$ giving an observable fast-rate generalization bound.

Let $n \ge 1$, let $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} P$, and let $\mathcal{F}$ be a countable class of measurable functions taking values in $[-1, 1]$ such that $P f^2 \le B \, P f$ for every $f \in \mathcal{F}$ and some $B > 0$. Fix $x > 0$ and set $c_1 = 2 (10 \vee B)$ and $c_2 = c_1 + 11$:

1. **Empirical fixed-point bound (Theorem 4.1).** Let $\hat{\psi}_n$ be any data-dependent sub-root function with unique positive fixed point $\hat{r}^*$ satisfying, for all $r \ge \hat{r}^*$,

$$
\hat{\psi}_n(r) \ge c_1 \, \hat{\mathcal{R}}_n\bigl(\{\,f \in \operatorname{star}(\mathcal{F}, 0) : P_n f^2 \le 2 r\,\}\bigr) + \frac{c_2 x}{n}.
$$

Then for every $K > 1$, with probability at least $1 - 3 e^{-x}$, every $f \in \mathcal{F}$ simultaneously satisfies

$$
P f \le \frac{K}{K - 1} P_n f + \frac{6 K}{B} \hat{r}^* + \frac{x (11 + 5 B K)}{n}.
$$

2. **Comparison to the population fixed point (Theorem 4.2).** Let $r^*$ be the unique positive fixed point of $\psi(r) = \mathbb{E} R_n\bigl(\{\,f \in \operatorname{star}(\mathcal{F}, 0) : P f^2 \le r\,\}\bigr)$, and let $\hat{r}^*$ be the fixed point of $\hat{\psi}_n(r) = c_1 \hat{\mathcal{R}}_n\bigl(\{\,f \in \operatorname{star}(\mathcal{F}, 0) : P_n f^2 \le 2 r\,\}\bigr) + \frac{c_2' x}{n}$ with $c_2' = 13$ and $c_3 = 26 \vee (c_2' + 2 c_1) / 3$. Whenever $r^* \ge c_3 x / n$, one has $r^* \le \hat{r}^* \le 9 (1 + c_1)^2 r^*$ with probability at least $1 - 4 e^{-x}$.

## Depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](bbm-localized-rademacher-fixed-point-bound.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Proof depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](bbm-localized-rademacher-fixed-point-bound.md)
- [Bousquet's concentration inequality for suprema of empirical processes](bousquet-talagrand-empirical-process-inequality.md)

## Expansion

A complete expansion derives Theorem 4.1 and Theorem 4.2 of Bartlett–Bousquet–Mendelson (2005) in two stages:

1. **Equivalence of population and empirical $L^2$ balls.** Apply Theorem 3.3 to $\mathcal{F}^2 = \{f^2 : f \in \mathcal{F}\}$, together with Talagrand's contraction lemma for $u \mapsto u^2$ on $[-1, 1]$, to show $P f^2 \le 2 P_n f^2 + c(r^* + x/n)$ and $P_n f^2 \le 2 P f^2 + c(r^* + x/n)$ on a high-probability event.
2. **Concentration of the empirical localized Rademacher average.** Apply Bousquet's self-bounding concentration inequality to $\hat{\mathcal{R}}_n(\operatorname{star}(\mathcal{F}, 0); 2 r)$ around $\mathcal{R}_n(\operatorname{star}(\mathcal{F}, 0); r)$ to prove $r^* \le \hat{r}^* \le 9(1 + c_1)^2 r^*$ with high probability.

- Prove that if $\psi$ and $\hat\psi_n$ are sub-root with fixed points $r^*$ and $\hat r^*$ and $\alpha\hat\psi_n(r^*) \le \psi(r^*) \le \hat\psi_n(r^*)$ for some $0 \le \alpha \le 1$, then $\alpha^2\hat r^* \le r^* \le \hat r^*$ (Bartlett, Bousquet and Mendelson, 2005, arXiv:math/0508275v1, Lemma 4.3, p. 19).
- Prove that for a class $\mathcal G$ with values in $[a, b]$ and $x > 0$, with probability at least $1 - e^{-x}$, $\mathbb E R_n(\mathcal G) \le \inf_{\alpha \in (0,1)}\bigl(\frac{1}{1-\alpha}\hat{\mathcal R}_n(\mathcal G) + \frac{(b-a)x}{4n\alpha(1-\alpha)}\bigr)$ (Bartlett, Bousquet and Mendelson, 2005, arXiv:math/0508275v1, Lemma A.4, p. 35).
- Prove that for a class $\mathcal G$ with values in $[a, b]$ and $x > 0$, with probability at least $1 - e^{-x}$, $\hat{\mathcal R}_n(\mathcal G) \le \inf_{\alpha > 0}\bigl((1+\alpha)\mathbb E R_n(\mathcal G) + \frac{(b-a)x}{2n}\bigl(\frac{1}{2\alpha} + \frac{1}{3}\bigr)\bigr)$ (stated without proof in Bartlett, Bousquet and Mendelson, 2005, arXiv:math/0508275v1, Lemma A.4 and its proof, p. 35).
- Prove that with $\psi_1(r) = \frac{c_1}{2}\mathbb E R_n(\{f \in \operatorname{star}(\mathcal F, 0) : P f^2 \le r\}) + \frac{(c_2 - c_1)x}{n}$, for every $r \ge \psi_1(r)$, with probability at least $1 - e^{-x}$, $\{f \in \operatorname{star}(\mathcal F, 0) : P f^2 \le r\} \subseteq \{f \in \operatorname{star}(\mathcal F, 0) : P_n f^2 \le 2r\}$ (Bartlett, Bousquet and Mendelson, 2005, arXiv:math/0508275v1, proof of Theorem 4.1, p. 20).
- Prove that with $\psi_2(r) = c_1\mathbb E R_n(\{f \in \operatorname{star}(\mathcal F, 0) : P f^2 \le r\}) + \frac{c_3 x}{n}$, for every $r \ge \psi_2(r)$, with probability at least $1 - e^{-x}$, $\{f \in \operatorname{star}(\mathcal F, 0) : P_n f^2 \le r\} \subseteq \{f \in \operatorname{star}(\mathcal F, 0) : P f^2 \le 2r\}$ (Bartlett, Bousquet and Mendelson, 2005, arXiv:math/0508275v1, proof of Theorem 4.2, p. 20).

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Theorem 4.1 and Theorem 4.2. <https://doi.org/10.1214/009053605000000282>
- V. Koltchinskii, *Local Rademacher complexities and oracle inequalities in risk minimization*, The Annals of Statistics 34(6) (2006), 2593–2656, Section 3 and Theorem 4. <https://doi.org/10.1214/009053606000001019>
- arXiv:math/0508275v1 (2005), read; published as P. L. Bartlett, O. Bousquet and S. Mendelson, Ann. Statist. 33 (2005), 1497–1537.
