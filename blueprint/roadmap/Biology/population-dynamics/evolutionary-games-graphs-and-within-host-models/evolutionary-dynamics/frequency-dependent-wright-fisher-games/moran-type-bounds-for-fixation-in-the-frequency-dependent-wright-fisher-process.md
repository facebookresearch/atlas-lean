# Moran-type bounds for fixation in the frequency-dependent Wright–Fisher process

Two strategies $A$ and $B$ play a symmetric $2\times2$ game with positive payoffs $a$ ($A$ vs $A$), $b$ ($A$ vs $B$), $c$ ($B$ vs $A$), $d$ ($B$ vs $B$). In a population of size $N$ with $i$ individuals of type $A$, fitnesses are $f_N(i)=1-w+w\frac{a(i-1)+b(N-i)}{N-1}$ and $g_N(i)=1-w+w\frac{ci+d(N-i-1)}{N-1}$ with selection parameter $w\in(0,1]$ (the model is defined for $w\in[0,1]$, and the assumption below fails at $w=0$, where $f_N\equiv g_N\equiv1$). The Wright–Fisher chain moves from $i$ to $\mathrm{Bin}(N,\xi_N(i))$, where

$$ \xi_N(i)=\frac{i f_N(i)}{i f_N(i)+(N-i)g_N(i)}, $$

and $p_N(i)$ is the probability of absorption at $N$ (fixation of $A$) from $i$. Assume (strong selection for $A$) that there are $N_0\ge2$ and constants $0<\alpha\le\gamma<1$ with $\alpha\le g_N(i)/f_N(i)\le\gamma$ for all $N\ge N_0$ and $1\le i\le N-1$; since $f_N,g_N$ are linear in $i$, this holds when $A$ strictly dominates, $a>c$ and $b>d$.

**Theorem.** With $\rho=e^{-2(1-\gamma)}$ and $\theta=e^{-2(1-\alpha)/\alpha}$,

$$ \frac{1-\rho^i}{1-\rho^N}\le p_N(i)\le\frac{1-\theta^i}{1-\theta^N}\qquad\text{for all }N\ge N_0,\ 1\le i\le N-1. $$

Both bounds have the form of the Moran fixation probability $(1-r^{-i})/(1-r^{-N})$ for a constant fitness ratio, so the frequency-dependent chain is sandwiched between two constant-selection benchmarks. Consequently $\liminf_{N\to\infty}p_N(i)>0$ for each fixed $i\ge1$, and $p_N(i_N)\to1$ whenever $i_N\to\infty$ (Corollary 3.8). For each fixed $N\ge N_0$, $p_N(i)$ is strictly increasing in $i$ (Corollary 3.7(ii)). For each fixed $N\ge N_0$ and $1\le i\le N-1$, on the parameter domain $\mathcal D$ of $w\in(0,1)$, $a>c>0$, $b>d>0$, $p_N(i)$ has partial derivatives in each of $a,b,c,d,w$ at every point, with $\partial p_N(i)/\partial b>0$ and $\partial p_N(i)/\partial c<0$, and, for $N\ge3$, also $\partial p_N(i)/\partial a>0$ and $\partial p_N(i)/\partial d<0$; and $\partial p_N(i)/\partial w>0$ at each point of $\mathcal D$ at which the standing assumption holds with an $N_0\le N$ (Corollary 3.7(i)).

## Remarks

The source states the sign in $w$ at a fixed population size over the whole domain: "For a fixed $n\geq N_0$ and $i\in\Omega_N^o$, consider $p_N(i)$ as a function of the parameters $w$ and $a,b,c,d$ which is defined within the domain described by Assumption 1’, namely in $\mathcal D$ … Then the partial derivatives of $p_N(i)$ with respect to any of the parameters $a,b,c,d,$ and $w$ exist anywhere within $\mathcal D$. Furthermore, $\frac{\partial p_N(i)}{\partial w}>0$" (Corollary 3.7(i), with $\Omega_N^o=\{1,\dots,N-1\}$), where $N_0$ is that of its Assumption 2.1 for one game; this fails, see the Expansion. Its proof derives the monotonicity in each parameter from "the corresponding monotonicity of $\xi_N(i)$" (Section 5.3). It states the positivity of the limit inferior "$\forall~i\in\mathbb N$" (Corollary 3.8(a)), where "$\mathbb Z_+$ stands for the set of nonnegative integers $\mathbb N\cup\{0\}$" (Section 2), so that $\mathbb N=\{1,2,\dots\}$.

## Depends on

- [Fixation probability of the Moran process](../../../../population-genetics/moran-model/moran-fixation.md)

## Expansion

The key step is a one-step exponential-moment inequality: for these $\rho,\theta$, $E[\rho^{X_{t+1}}\mid X_t=i]\le\rho^i$ and $E[\theta^{X_{t+1}}\mid X_t=i]\ge\theta^i$ for every interior $i$, using the binomial generating function $(1-\xi(1-x))^N$ and the bounds on $g_N/f_N$. Hence $\rho^{X_t}$ is a bounded supermartingale and $\theta^{X_t}$ a bounded submartingale. Optional stopping at the absorption time gives $\rho^i\ge p_N(i)\rho^N+1-p_N(i)$ and the reverse inequality for $\theta$, which rearrange to the two bounds. Monotonicity in $i$ comes from a coupling of binomial processes driven by ordered success probabilities.

Two misprints of the arXiv text are corrected on this page. First, its Assumption 1′ is printed as $w>0$, $a>b$, $c>d$, while the domain $D$ of its Corollary 3.7 and the strict dominance of $A$ that it derives from the standing assumption are $a>c$ and $b>d$; the printed form does not imply the standing assumption (for $a=2$, $b=1$, $c=3$, $d=1/2$ it holds, yet $g_N(N-1)/f_N(N-1)\to(1+2w)/(1+w)>1$). Second, after its Lemma 3.3 it calls $\rho^{X_t}$ a submartingale and $\theta^{X_t}$ a supermartingale; the inequalities of that lemma make $\rho^{X_t}$ a supermartingale and $\theta^{X_t}$ a submartingale, which is what the optional stopping inequalities written right after it use.

The following is derived here, not stated in the source. At a fixed $N$ the sign in $w$ can fail on $\mathcal D$: for $N=2$ and $(a,b,c,d)=(4,2,3,1)$, the only interior state has $f_2(1)=1+w$ and $g_2(1)=1+2w$, so $\xi_2(1)=(1+w)/(2+3w)$ decreases in $w$, and $p_2(1)=\xi_2(1)^2/\bigl(\xi_2(1)^2+(1-\xi_2(1))^2\bigr)$ is $25/61$ at $w=1/4$ but $9/25$ at $w=1/2$; for a game that satisfies the standing assumption with $N_0=2$ (such as $(a,b,c,d)=(2,2,1,1)$), the source's statement covers $N=2$ at this point. Writing $f_N=1-w+wF$ and $g_N=1-w+wG$, with $F$ and $G$ the mean payoffs, $\partial(g_N/f_N)/\partial w=(G-F)/f_N^2$ and $g_N-f_N=w(G-F)$, so $\partial\xi_N(j)/\partial w$ has the sign of $f_N(j)-g_N(j)$. Where the standing assumption holds with an $N_0\le N$, $g_N(j)<f_N(j)$ at every interior state $j$, so each $\xi_N(j)$ increases in $w$, and the comparison of binomial chains that the source uses for the other parameters gives $\partial p_N(i)/\partial w>0$. Read with $N_0$ depending on the point, given by the source's formula after Assumption 1′ (which is $4$ at $(4,2,3,1)$), the source's clause is a case of the statement's, which takes any $N_0$ with which the standing assumption holds at that point.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, "Moran-type bounds for the fixation probability in a frequency-dependent Wright–Fisher model", Journal of Mathematical Biology 76 (2018) 1–35, <https://doi.org/10.1007/s00285-017-1137-2>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1609.00838v1.
- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, "Moran-type bounds for the fixation probability in a frequency-dependent Wright–Fisher model", arXiv:1609.00838v1 (2016), <https://doi.org/10.48550/arXiv.1609.00838>: Section 2 (the model and Assumption 2.1), Lemma 3.3 (the one-step inequalities, with the constants of Eq. (20)), Theorem 3.4 (the explicit bounds), Corollary 3.7 (monotonicity in the initial state and the partial derivatives in the parameters) with its proof in Section 5.3, and Corollary 3.8 (the large-population consequences).
