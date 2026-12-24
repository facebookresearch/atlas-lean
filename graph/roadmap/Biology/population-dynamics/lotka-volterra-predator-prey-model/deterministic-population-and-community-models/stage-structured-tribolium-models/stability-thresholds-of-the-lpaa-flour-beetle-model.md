# Stability thresholds of the LPAA flour beetle model

**Model.** The LPAA model splits the adult class of the classical larva–pupa–adult (LPA) model of *Tribolium* into newly emerged (callow) adults $A_1$ and mature adults $A_2$. With a two-week time step,

$$\begin{aligned}
L(t+1)&=bA_2(t)e^{-c_1A_2(t)},\\
P(t+1)&=(1-\mu_l)L(t),\\
A_1(t+1)&=(1-\mu_p)P(t),\\
A_2(t+1)&=A_1(t)e^{-c_2A_2(t)}+(1-\mu_a)A_2(t),
\end{aligned}$$

where $b>0$ is fecundity, $\mu_l,\mu_p,\mu_a\in(0,1)$ are larval, pupal and adult mortalities, and $c_1,c_2>0$ measure cannibalism of eggs and of callow adults by mature adults. The inherent net reproductive number is

$$R_0=\frac{b(1-\mu_l)(1-\mu_p)}{\mu_a}.$$

**Theorem.** In items 1 and 2 the state space is the nonnegative orthant.

1. The region $\Omega=\{(L,P,A_1,A_2)\in\mathbb R_{\ge 0}^4 : L\le\hat L,\ P\le\hat P,\ A_1\le\hat A_1,\ A_2\le\hat A_1/\mu_a+A_2(0)\}$, with $\hat L=\frac{b}{ec_1}$, $\hat P=(1-\mu_l)\hat L$ and $\hat A_1=(1-\mu_p)\hat P$, is positively invariant.
2. The extinction equilibrium $E^0$ is locally and globally asymptotically stable if $R_0<1$, and unstable if $R_0>1$.
3. For $R_0>1$ there is a unique positive equilibrium $E^*$, with $A_2^*=\dfrac{\ln R_0}{c_1+c_2}$, $A_1^*=\mu_aA_2^*e^{c_2A_2^*}$, $L^*=bA_2^*e^{-c_1A_2^*}$ and $P^*=(1-\mu_l)L^*$. It is locally asymptotically stable when

$$1<R_0<\min\Big\{\exp\Big(1+\frac{c_2}{c_1}\Big),\ \exp\Big(\frac{1-\mu_a}{\mu_a}\Big(1+\frac{c_1}{c_2}\Big)\Big)\Big\}$$

Moreover, $E^*$ attracts every orbit starting from a nonzero state in $\mathbb R_{\ge 0}^4$ when

$$1<R_0<\min\Big\{e,\ \frac{ec_1(1-\mu_a)}{c_2\mu_a}\Big\}.$$

## Remarks

The source's claims beyond the statement above. For the parameter slice with $c_2=0$ and $\mu_p=0$, the authors report sustained cycles beyond their stability regions (end of Section 7 and Figure 4). With the other parameters held at their fitted medians, the adult-mortality sweep shows no evidence of chaos in the LPAA simulations, while some mortality values give evidence of chaos in the LPA simulations (Section 8, Figure 8). These are numerical observations.

## Proof sketch

At $E^0$ the linearization is a non-negative projection matrix, and by Perron–Frobenius its dominant eigenvalue is below $1$ iff $R_0<1$. The full projection matrix is dominated entrywise by the inherent one, so a comparison argument upgrades local to global stability. At $E^*$ the balance $\mu_a=b(1-\mu_l)(1-\mu_p)e^{-(c_1+c_2)A_2^*}$ gives $A_2^*=\ln R_0/(c_1+c_2)$. Local stability follows the Cushing–Zhou argument for the LPA model: the Jacobian at $E^*$ is non-negative and primitive exactly when $A_2^*<1/c_1$ and $A_2^*<\frac{1-\mu_a}{c_2\mu_a}$, which translate into the stated bounds on $R_0$. The stronger condition gives global stability. When fitted to new laboratory census data on *Tribolium confusum*, the LPA model gave biologically implausible parameters, while the LPAA model fitted better.

## Expansion

No single declaration states this whole theorem, so the page links none. Its parts are stated, unlinked, in the namespace `Domains.Biology.Ecology.LPAATribolium`, and each declaration's hypotheses on the parameters follow from the page's:

- the model: `lpaaMap`, with the formula for $R_0$ given as a hypothesis in the results for items 2 and 3;
- item 1: `mapsTo_lpaaMap` proves positive invariance with the bound $A_2 \le \hat A_1/\mu_a + K$ for any $K \ge 0$; the page takes $K = A_2(0)$;
- item 2: `lpaaMap_extinction` (for $R_0 < 1$, local asymptotic stability on the nonnegative orthant and convergence of every nonnegative orbit to $E^0$; for $R_0 > 1$, $E^0$ is not Lyapunov stable on the orthant);
- item 3, the positive equilibrium: `lpaaMap_eq_self_iff` (the fixed points in $\mathbb R^4$ are exactly $E^0$ and $E^*$, and $E^*$ is positive);
- item 3, local stability: `isLocallyAsymptoticallyStableOn_lpaaMap`, stated on all of $\mathbb R^4$;
- item 3, global attraction: `lpaaMap_global_stability`, which also gives local asymptotic stability on the orthant.

## Sources

- Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy and Yang Kuang, "Dynamics of an LPAA Model for Tribolium Growth: Insights into Population Chaos", *SIAM Journal on Applied Mathematics* 84 (2024), 2300–2320, <https://doi.org/10.1137/24m1633881>. Preprint version: arXiv:2411.14603 (2024), Section 2 (LPAA model), Lemma 4.1 (invariant region), Theorem 5.1 (extinction equilibrium and $R_0$), Theorem 6.1 (local stability of the positive steady state), Theorem 7.1 (global stability), Section 8 (bifurcations), <https://doi.org/10.48550/arXiv.2411.14603>.
