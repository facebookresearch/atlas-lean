# Invasion fitness and trait substitution under horizontal transfer

**Model.** Bacteria carry a trait $x$ in the trait space $\mathcal X$, a compact subset of $\mathbb{R}^d$ (the source's Section 2.1), inherited vertically (birth rate $b(x)$, death rate $d(x)$, logistic competition kernel $C(x,y)$, growth rate $r(x)=b(x)-d(x)$) and transferred horizontally: an $x$-individual meeting a $y$-individual converts it to $x$ at rate $\tau(x,y)/(\beta+\mu N)$, where $N$ is the population size; $(\beta,\mu)=(1,0)$ is density-dependent, $(0,1)$ frequency-dependent, and $\beta,\mu>0$ the Beddington–DeAngelis form. Let $\alpha(x,y)=\tau(x,y)-\tau(y,x)$ be the net transfer rate. Under the source's Assumptions (H) (as $K\to\infty$ the $K$-scaled rates converge uniformly to continuous limits $b$, $d$, $C$ and $h(x,y,\nu)=\tau(x,y)/(\beta+\mu\langle\nu,1\rangle)$, with $\tau$ continuous, $b(x)-d(x)>0$ and $C(x,y)>0$ for all traits), with mutation probability $p_K\to0$, two traits $x,y$, and initial densities $(N^{x,K}_0,N^{y,K}_0)$ converging in probability to $(n^x_0,n^y_0)$, the rescaled densities converge in probability as $K\to\infty$ (Proposition 4.1) to the solution of

$$\begin{aligned} \dot n^x&=\Big(r(x)-C(x,x)n^x-C(x,y)n^y+\frac{\alpha(x,y)}{\beta+\mu(n^x+n^y)}n^y\Big)n^x,\\ \dot n^y&=\Big(r(y)-C(y,x)n^x-C(y,y)n^y-\frac{\alpha(x,y)}{\beta+\mu(n^x+n^y)}n^x\Big)n^y . \end{aligned}$$

**Proposition (phase portrait).** Under (H), so that $r(x),r(y)>0$ and $C>0$, the function $1/(uv)$ is a Dulac function, so there are no periodic orbits in the open quadrant. The boundary equilibria are $(0,0)$ (unstable), $(\bar n^x,0)$ and $(0,\bar n^y)$ with $\bar n^x=r(x)/C(x,x)$; the transverse stability of $(\bar n^x,0)$ is given by the sign of the invasion fitness

$$S(y;x)=r(y)-\frac{C(y,x)\,r(x)}{C(x,x)}+\frac{\alpha(y,x)\,r(x)}{\beta C(x,x)+\mu r(x)} .$$

There are at most $3$ interior equilibria for Beddington–DeAngelis transfer, at most $2$ for frequency-dependent and at most $1$ for density-dependent transfer (or a line of equilibria), with the possible configurations fixed by an index argument.

**Invasion probability.** A single mutant $y$ in a resident population at $\bar n^x$ invades with probability, as $K\to\infty$,

$$[P(y;x)]_+,\qquad P(y;x)=\frac{S(y;x)}{b(y)+\tau(y,x)\bar n^x/(\beta+\mu\bar n^x)} .$$

**Theorem (trait substitution sequence).** Assume the source's Assumptions (H): as $K\to\infty$ the $K$-scaled birth and death rates $b_K,d_K$, competition kernel $KC_K$ and transfer rates $Kh_K$ converge uniformly to continuous limits $b$, $d$, $C$ and $h(x,y,\nu)=\tau(x,y)/(\beta+\mu\langle\nu,1\rangle)$ (the source's (3.2), with $\tau$ continuous and $\langle\nu,1\rangle$ the total mass), and $b(x)-d(x)>0$ and $C(x,y)>0$ for all traits $x,y$. Assume rare mutations (mutation probability $p_K$ with $\log K\ll1/(Kp_K)\ll e^{VK}$ for every $V>0$, the source's (5.1)) and the "invasion implies fixation" assumption (IIF). Start from a monomorphic population $\nu^K_0=N^K_0\delta_{x_0}$ with $N^K_0\to\bar n^{x_0}$ and $\sup_K\mathbb E((N^K_0)^3)<\infty$. Then the population process at time scale $t/(Kp_K)$ converges to $\bar n^{Y_t}\delta_{Y_t}$ in the sense of finite-dimensional distributions on $M_F(\mathcal X)$ and in the sense of occupation measures in $M_F(\mathcal X\times[0,T])$ for every $T>0$, where $M_F$ denotes finite measures and $\mathcal X\subset\mathbb{R}^d$ the compact trait space (Theorem 5.1), where $Y$ is a pure-jump process started at $Y_0=x_0$ jumping from $x$ to $y$ at rate $b(x)\,\bar n^x\,[P(y;x)]_+\,m(x,dy)$, $m$ being the mutation kernel.

## Expansion

At a resident equilibrium, a rare mutant lineage is a birth–death process whose births include vertical reproduction $b(y)$ and conversions of residents $\tau(y,x)\bar n^x/(\beta+\mu\bar n^x)$, and whose deaths include natural death, competition and being converted back; its supercriticality and survival probability give $S$ and $P$. Because transfer adds the term $\alpha(y,x)r(x)/(\beta C(x,x)+\mu r(x))$ to invasion fitness, a trait that lowers growth ($r(y)<r(x)$) can still invade and fix if it transfers efficiently; iterating such substitutions along the trait substitution sequence can drive the population to ever lower size and even extinction (evolutionary suicide), with frequency-dependent transfer most prone to it.

## Sources

- Sylvain Billiard, Pierre Collet, Régis Ferrière, Sylvie Méléard, Viet Chi Tran, "Stochastic dynamics for adaptation and evolution of microorganisms", arXiv:1610.00983: Propositions 3.2 and 4.1 (large-population limits), Propositions 4.2–4.5 (Dulac function, boundary equilibria and invasion fitness, number and type of interior equilibria), Section 3 (Assumptions (H)), Section 5.1 (invasion probability), Theorem 5.1 with (5.1) and (IIF) (trait substitution sequence). <https://doi.org/10.48550/arXiv.1610.00983> Published version: European Congress of Mathematics (2018) 525–550, <https://doi.org/10.4171/176-1/25>.
