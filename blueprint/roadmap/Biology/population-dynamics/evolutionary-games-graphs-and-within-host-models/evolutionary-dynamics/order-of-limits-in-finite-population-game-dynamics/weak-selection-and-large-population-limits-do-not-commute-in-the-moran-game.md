# Weak-selection and large-population limits do not commute in the Moran game

**Model.** In a Moran process of size $N$ with strategies $A,B$ and payoff matrix $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ (row player's payoff against $A$, $B$), the fitnesses with $i$ $A$-players are $f_A(i)=\frac{a(i-1)+b(N-i)}{N-1}$ and $f_B(i)=\frac{ci+d(N-i-1)}{N-1}$, and the fixation probability of a single $A$ is

$$\rho_A=\Big(1+\sum_{k=1}^{N-1}\prod_{j=1}^k\frac{f_B(j)}{f_A(j)}\Big)^{-1}.$$

Weak selection replaces each payoff $x$ by $1+wx$ with $w\to0$. A statement $S(N,w)$ holds in the *$wN$ limit* if $\exists N^\ast\,\forall N\ge N^\ast\,\exists w^\ast\,\forall w<w^\ast$: $S(N,w)$; it holds in the *$Nw$ limit* if $\exists w^\ast\,\forall w<w^\ast\,\exists N^\ast\,\forall N\ge N^\ast$: $S(N,w)$ (Definitions 1 and 3; here $w^\ast>0$ and $0<w<w^\ast$). For functions $f(N,w)$ and $g(N,w)$, *$f\sim g+o(w)$ in the $wN$ limit* means $f(N,w)=g(N,w)+wR(N,w)$ with $\lim_{N\to\infty}\lim_{w\to0}R(N,w)=0$, and *$f\sim g+o(w)$ in the $Nw$ limit* means the same with $\lim_{w\to0}\lim_{N\to\infty}R(N,w)=0$ (Definitions 2 and 4). The asymptotic statements below are meant in this sense.

**Theorem ($wN$ limit).** In the $wN$ limit,

$$\rho_A\sim\frac1N+\frac w6(a+2b-c-2d)+o(w),$$

$\rho_A>1/N$ iff $a+2b>c+2d$ (or equality and $b>c$), and $\rho_A>\rho_B$ iff $a+b>c+d$ (or equality and $b>c$).

**Theorem (large-population limit at fixed payoffs).** For positive payoffs, with $I=\int_0^1\ln\frac{d+x(c-d)}{b+x(a-b)}\,dx$,

$$\lim_{N\to\infty}\rho_A=\begin{cases}0 & b\le d,\ \text{or } b>d,\ a<c,\ I>0,\\ \dfrac{(b-d)(c-a)}{b(c-a)+c(b-d)\sqrt{ac/(bd)}} & b>d,\ a<c,\ I=0,\\ \dfrac{b-d}{b} & b>d \text{ and } (a\ge c \text{ or } I<0).\end{cases}$$

**Corollary ($Nw$ limit).** Suppose that $a+b\ne c+d$, or $a=c$, or $b=c$. In the $Nw$ limit, $\rho_A\sim(b-d)w+o(w)$ if $b>d$ and $a+b>c+d$; $\rho_A\sim\frac{b-d}2w+o(w)$ if $b>d$, $a+b=c+d$ and $b=c$; and $\rho_A=o(w)$ otherwise. Hence $\rho_A>1/N$ iff $b>d$ and $a+b\ge c+d$, or $b=d$ and $a>c$, or $b=d$, $a=c$, $b>c$. The condition $\rho_A>\rho_B$ is the same as in the $wN$ limit: $a+b>c+d$, or $a+b=c+d$ and $b>c$.

So, when $a+b\ne c+d$, or $a=c$, or $b=c$, the order of limits changes the fixation asymptotics and the criterion for beating a neutral mutant (the one-third-type rule $a+2b>c+2d$ versus $b>d$ and $a+b\ge c+d$), but not the criterion for one strategy to be favored over the other.

## Remarks

Sample and Allen state their Corollaries 5, 7 and 9 without the condition that $a+b\ne c+d$, or $a=c$, or $b=c$. For $a+b=c+d$ they give "$\rho_A \sim \frac{b-d}{2}w + o(w)$ if $b > d$ and $a + b = c + d$" (Corollary 5), "$\rho_A > \frac{1}{N}$ in the $Nw$ limit if and only if one of the following holds: (i) $b > d$ and $a + b \ge c + d$ (ii) $b = d$ and $a > c$ (iii) $b = d$, $a = c$ and $b > c$" (Corollary 7), and "$\rho_A > \rho_B$ in the $Nw$ limit if and only if one of the following holds: (i) $a + b > c + d$ (ii) $a + b = c + d$ and $b > c$" (Corollary 9), and they conclude that "Interestingly, however, the conditions are the same for $\rho_A > \rho_B$" in the $Nw$ and $wN$ limits (Section 6). They derive them from the expansion "$I = \frac{w}{2}(c - a + d - b) + \mathcal{O}(w^2)$" (Eq. (49)), by which the case "$b > d$, $a < c$ and $I = 0$" is, they write, "under weak selection … equivalent to $(b > d) \wedge (a + b = c + d)$" (proof of Corollary 5). For $a+b=c+d$, the integral $I$ of the payoffs $1+wx$ is $0$ for small $w>0$ only when $a=c$ or $b=c$, and otherwise the three corollaries and that conclusion fail; see the Expansion.

## Expansion

In the $wN$ order, expanding $\prod_j f_B(j)/f_A(j)$ to first order in $w$ at fixed $N$ and then letting $N\to\infty$ gives a sum of linear payoff differences averaged over the frequency path, which yields the coefficient $\frac16(a+2b-c-2d)$. In the $Nw$ order, the products behave like $\exp\big(N\int_0^{k/N}\ln\tilde f(x)dx\big)$ with $\tilde f=f_B/f_A$ in the frequency limit; the sum is dominated by its first terms when $\tilde f(0)=d/b<1$ (giving the branching-process survival probability $(b-d)/b$ of a rare mutant) and by the endpoint $x=1$ when $I$ decides whether a fitness valley is crossable. Weak selection then linearizes $(b-d)/b$ to $(b-d)w$. The ratio $\rho_A/\rho_B=\prod_jf_A(j)/f_B(j)\approx e^{-NI}$ depends on the sign of $I$, which to first order in $w$ is the sign of $c+d-a-b$ in either order.

Derived here, not stated in the source: with the payoffs $1+wx$, the integral of Theorem 4 has the expansion $I=\frac w2(c+d-a-b)-\frac{w^2}{6}\bigl(c^2+cd+d^2-a^2-ab-b^2\bigr)+O(w^3)$, and when $a+b=c+d$ the second-order coefficient is $\frac16(a-c)(c-b)$. In that case $I=0$ if $a=c$, since then $b=d$ and the integrand vanishes, and if $b=c$, since then $a=d$ and the integrand is odd about $x=\frac12$; otherwise $I$ has the sign of $(a-c)(c-b)$ for all small $w>0$. Without the condition of the corollary, all three of its parts fail. For the payoffs $(a,b,c,d)=(2,2,3,1)$, $\rho_A>\rho_B$ fails in the $wN$ limit, since $b<c$; but $I<0$, so $\rho_A>\rho_B$ for all large $N$ (Theorem 8), and $\rho_A>\rho_B$ holds in the $Nw$ limit. For $(2,3,4,1)$, $b>d$ and $a+b=c+d$, but $I<0$, so $\rho_A\to\frac{(b-d)w}{1+bw}$ as $N\to\infty$ (Theorem 4) and $\rho_A\sim(b-d)w+o(w)$ in the $Nw$ limit, not $\frac{b-d}2w+o(w)$. For $(1,3,2,2)$, $b>d$, $a<c$ and $a+b=c+d$, but $I>0$, so none of the conditions of Theorem 6 holds, and $\rho_A>1/N$ fails in the $Nw$ limit, while Corollary 7 (i) gives it.

## Depends on

- [Uniqueness of the Moran fixation probability](../../../../population-genetics/genetic-drift-and-discrete-models/moran-model/eq-moran-fixation.md)

## Sources

- Christine Sample, Benjamin Allen, "The limits of weak selection and large population size in evolutionary game theory", *Journal of Mathematical Biology* 75 (2017), 1285–1317, <https://doi.org/10.1007/s00285-017-1119-4>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1610.07081v1.
- Christine Sample, Benjamin Allen, "The limits of weak selection and large population size in evolutionary game theory", arXiv:1610.07081v1 (2016): Definitions 1–4 (orders of limits), Theorems 1–3 ($wN$ limit), Theorem 4 and Corollary 5 (large-$N$ limit and $Nw$ asymptotics), Theorem 6 and Corollary 7 ($\rho_A>1/N$), Theorem 8 and Corollary 9 ($\rho_A>\rho_B$), and Section 6 (Discussion), <https://doi.org/10.48550/arXiv.1610.07081>.
