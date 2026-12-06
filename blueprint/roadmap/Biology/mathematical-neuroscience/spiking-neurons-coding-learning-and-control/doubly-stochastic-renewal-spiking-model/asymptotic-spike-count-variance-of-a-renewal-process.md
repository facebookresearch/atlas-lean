# Asymptotic spike-count variance of a renewal process

Let the inter-event intervals be independent positive random variables with a common probability density $f$, distribution function $F$, mean $\mu$, variance $\sigma^2$ and finite third moment, with third central moment $\mu_3$. Let $N_T$ be the number of events in $(0,T]$ of the equilibrium renewal process with these intervals, defined on [the mean count of an equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md). Then, as $T \to \infty$,

$$\operatorname{Var}(N_T) = \frac{\sigma^2}{\mu^3}\,T + \frac{\sigma^4}{2\mu^4} + \frac{1}{6} - \frac{\mu_3}{3\mu^3} + o(1).$$

If moreover $\int_0^\infty e^{\varepsilon x}f(x)\,dx<\infty$ for some $\varepsilon>0$, the remainder is $O(T^{-1})$.

Since $\mathbb{E}(N_T)=T/\mu$, the Fano factor $\operatorname{Var}(N_T)/\mathbb{E}(N_T)$ tends to the squared coefficient of variation $\sigma^2/\mu^2$ of the intervals, and the constant term is a finite-window correction that depends on the interval skewness.

## Depends on

- [Mean count of an equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md)

## Proof depends on

- [Mean count of an equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md)
- [Renewal processes](../../../../Probability/point-processes/renewal-processes/renewal-processes.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Expansion

Let $H(u)=\sum_{r\ge1}F^{*r}(u)$ be the mean count of the ordinary renewal process, which starts with an event at time $0$, and put $\lambda=1/\mu$.

1. Exact identity. For every $T\ge0$,
   $\operatorname{Var}(N_T)=\lambda\int_0^T\{1+2(H(u)-\lambda u)\}\,du$.
   The factorial moment $\mathbb E\,N_T(N_T+1)$ has Laplace transform $2/(\mu s^2(1-\hat f(s)))$, the mean has transform $1/(\mu s^2)$, and $H$ has transform $\hat f(s)/(s(1-\hat f(s)))$. So $\mathbb E\,N_T^2$ and $\lambda\int_0^T(1+2H(u))\,du$ both have transform $(1+\hat f(s))/(\mu s^2(1-\hat f(s)))$ for $s>0$. Both are nondecreasing in $T$ and vanish at $T=0$, so, as on the mean page, the finite measures obtained by weighting their increments with $e^{-T}$ have equal transforms at the nonnegative integers and are equal. Subtracting $(\mathbb E N_T)^2=\lambda^2T^2$ gives the identity.
2. Put $K_1=\tfrac12\lambda^2\mathbb E X^2-1$, $K_2=(\tfrac12\lambda^2\mathbb E X^2)^2-\tfrac16\lambda^3\mathbb E X^3$ and $A(u)=H(u)-\lambda u-K_1$. Since $(1+2K_1)\lambda=\sigma^2/\mu^3$, the identity reads $\operatorname{Var}(N_T)=\sigma^2T/\mu^3+2\lambda\int_0^T A(u)\,du$.
3. A density makes $F$ nonlattice. For a nonlattice law with finite third moment, $\lambda\int_0^T A(u)\,du\to K_2$ as $T\to\infty$. Hence $\operatorname{Var}(N_T)=\sigma^2T/\mu^3+2K_2+o(1)$, the remainder being $-2\lambda$ times the tail of a convergent improper integral. With $\mathbb E X^2=\sigma^2+\mu^2$ and $\mathbb E X^3=\mu_3+3\mu\sigma^2+\mu^3$, $2K_2=\sigma^4/(2\mu^4)+1/6-\mu_3/(3\mu^3)$.
4. Under the exponential moment, $1-F(x)\le e^{-\varepsilon x}\int_0^\infty e^{\varepsilon u}f(u)\,du$, so $1-F(x)=o(e^{-r_1x})$ for every $0<r_1<\varepsilon$. The second moment is finite, and $F$ is strongly nonlattice because its characteristic function tends to $0$ at infinity, $F$ having a density. The exponential renewal theorem then gives $A(x)=o(e^{-rx})$ for some $r>0$; its renewal function also counts the event at time $0$, so it equals $1+H$. Hence the tail $\int_T^\infty A(u)\,du$ in step 3 is $o(e^{-rT})$, and in particular the remainder is $O(T^{-1})$.

For a Poisson process ($\sigma^2=\mu^2$, $\mu_3=2\mu^3$) the constant vanishes, and $N_T$ is Poisson with mean $T/\mu$, so $\operatorname{Var}(N_T)=T/\mu$ exactly.

**Derived counterexample.** Let the inter-event intervals be independent, each exponential with a rate drawn afresh for that interval from the density $\tfrac72u^{5/2}$ on $(0,1)$; equivalently, they are independent with density $f(x)=\int_0^1 \tfrac72u^{7/2}e^{-ux}\,du$. Then $\mathbb E X^j=j!\cdot\tfrac72/(\tfrac72-j)$ for $j=1,2,3$, so $\mu=7/5$, $\mathbb E X^2=14/3$ and $\mathbb E X^3=42$, while $\mathbb E X^4=\infty$. Writing $Q(s)=1-\hat f(s)=\tfrac72 s\int_0^1u^{5/2}/(u+s)\,du$, the substitution $u=w^2$ gives

$$Q(s)=\mu s-\tfrac73s^2+7s^3-7s^{7/2}\arctan(1/\sqrt s).$$

By step 1 and the mean page, $\operatorname{Var}(N_T)$ has Laplace transform $2/(\mu s^2Q(s))-1/(\mu s^2)-2/(\mu^2s^3)$ in $T$. As $s\downarrow0$, $\arctan(1/\sqrt s)=\pi/2+O(\sqrt s)$, and this transform equals $v/s^2+c/s+7\pi/(\mu^3\sqrt s)+O(1)$, where $v$ and $c$ are the linear coefficient and the constant of the statement. The remainder $R(T)=\operatorname{Var}(N_T)-vT-c$ is bounded on $[0,1]$. If $|R(T)|\le C/T$ for $T\ge1$, splitting its Laplace integral at $1$ and at $1/s$ bounds it by $\sup_{[0,1]}|R|+C\log(1/s)+Cs\int_{1/s}^\infty e^{-sT}\,dT$, which is $O(\log(1/s))$. The term $7\pi/(\mu^3\sqrt s)$ rules this out, so the remainder is not $O(T^{-1})$ for this law.

## Remarks

Theorem 1 in Supplementary Note 1.1 of the 2025 source ([Supplementary Information](https://static-content.springer.com/esm/art%3A10.1038%2Fs41467-025-63821-4/MediaObjects/41467_2025_63821_MOESM1_ESM.pdf), p. 2), reported as Eq. (10) of its main text, states the expansion with an $O(T^{-1})$ remainder for an interval density with finite first three moments. Its proof expands $\hat f$ under the assumption that $\hat f$ is analytic on a half-plane $\operatorname{Re}s>-s_0$ with $s_0>0$ (p. 4, after Eq. (9)), and inverts the resulting small-$s$ expansion. The proof of the two stated rates does not invert a truncated expansion: the $o(1)$ remainder comes from the exact identity of step 1 and the limit of step 3, and the faster remainder from the exponential renewal theorem of step 4. When the Laplace integral of $f$ converges on a half-plane $\operatorname{Re}s>-s_0$, $\int_0^\infty e^{\varepsilon x}f(x)\,dx<\infty$ for every $0<\varepsilon<s_0$, so the second clause of the statement applies. The derived counterexample at the end of the Expansion shows that some assumption beyond three finite moments is needed for an $O(T^{-1})$ remainder.

## Sources

- D. J. Daley and N. R. Mohan, *Asymptotic behaviour of the variance of renewal processes and random walks*, Annals of Probability 6 (1978), 516–521. <https://doi.org/10.1214/aop/1176995536> The first line of Eq. (4.1) (p. 520) is the exact stationary identity of step 1; for a renewal process the term $H(-u)$ vanishes. The derivation leading to Eq. (2.14) (p. 519) proves $\lambda\int_{-\infty}^x[H(u)-\lambda L(u)-K_1I(u)]\,du\to K_2$ for a nonlattice law with finite third absolute moment, using the general renewal theorem (2.7)–(2.8) (p. 518); for a renewal process the integrand vanishes on $(-\infty,0)$, which gives step 3. The asymptotic form in the second line of Eq. (4.1) is not used.
- C. Stone, *On moment generating functions and renewal theory*, Annals of Mathematical Statistics 36 (1965), 1298–1301, Theorem, part (ii) (p. 1298): for a lattice or strongly nonlattice law with finite second moment and $1-F(x)=o(e^{-r_1x})$, the renewal function $\sum_{n\ge0}F^{*n}(x)$ equals $x/\mu+\mathbb E X^2/(2\mu^2)+o(e^{-rx})$ in the nonlattice case, for some $r>0$. This gives step 4. <https://doi.org/10.1214/aoms/1177700003>
- C. Aghamohammadi, C. Chandrasekaran and T. A. Engel, *A doubly stochastic renewal framework for partitioning spiking variability*, Nature Communications 16 (2025), 8656, Eqs. (9)–(10) in Methods, "Partitioning variability", presented there as Theorem 1 of Supplementary Note 1.1. <https://doi.org/10.1038/s41467-025-63821-4> (PMCID: PMC12484930) In Supplementary Note 1.1, Theorem 1 is stated on p. 2; the proof, Eqs. (1)–(3) and (5)–(8) (pp. 2–3), gives the exact transforms of step 1, and the expansion of $\hat f$ on p. 4 is the one described in the Remarks.
