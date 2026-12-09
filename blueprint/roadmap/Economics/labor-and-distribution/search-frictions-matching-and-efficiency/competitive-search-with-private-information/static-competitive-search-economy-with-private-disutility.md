
# Static competitive search economy with private match-specific disutility

A unit mass of risk-neutral workers, all initially unemployed, and a large mass of risk-neutral employers meet in a one-period labor market. An employer pays an entry cost $k > 0$ to post a vacancy. A match produces $y$, and the worker privately draws a match-specific disutility of labor $v$ from a distribution function $F$ on $\mathbb R$ with $F(v) = 0$ for $v < \underline v$ and $F(v) = 1$ for $v \ge \bar v$, where $\underline v < \bar v$; on $[\underline v, \bar v]$, $F$ is differentiable with density $f > 0$, and the hazard ratio satisfies the *monotone hazard rate condition* $\frac{d}{dv}\bigl[F(v)/f(v)\bigr] > 0$. The page requires $F(\underline v)=0$ and $f(v)=0$ at every $v\notin[\underline v,\bar v]$. On $[\underline v,\bar v]$, $f$ is the derivative of $F$ within that interval; the derivatives of $F$ and $F/f$ are one-sided at its endpoints. In the integrals below, $dF(v)=f(v)\,dv$, with oriented limits. An unemployed worker gets $b \ge 0$, with $y - \underline v > b$.

Search is directed: employers post wages $w \ge 0$, and each worker chooses which wage to search for. In the submarket for $w$ with tightness $\theta$ (posted vacancies per searching worker), a worker meets an employer with probability $m(\theta)$ and an employer meets a worker with probability $m(\theta)/\theta$, where $m \colon [0, \infty) \to [0, 1]$ satisfies $m(\theta) \le \min\{\theta, 1\}$, is continuous and twice differentiable, and has $m' > 0$ and $m'' < 0$. The first and second derivatives of $m$ at zero are taken from the right. On this page $m(\theta)/\theta$ means $m'(0)$ at $\theta = 0$ and $0$ at $\theta = \infty$, and $m(\infty)$ means $\lim_{\theta \to \infty} m(\theta)$, which exists because $m$ is increasing and bounded by $1$. After meeting an employer offering $w$, a worker of disutility $v$ accepts the job if and only if $w - v \ge b$.

A *competitive search equilibrium* consists of a set $W\subseteq[0,\infty)$ of posted wages, a hiring-cutoff function $\hat V:\mathbb R\to\mathbb R$, a tightness function $\Theta:\mathbb R\to[0,\infty]$ and a utility level $U\ge0$. Both functions are unrestricted at negative wages; the equilibrium conditions are:

- (profit maximization and free entry) for all $w \ge 0$, $\dfrac{m(\Theta(w))}{\Theta(w)}\, F(\hat V(w))\, (y - w) - k \le 0$, with equality if $w \in W$;
- (optimal application) for all $w \ge 0$,

    $$U \ge m(\Theta(w)) \int_{\underline v}^{\hat V(w)} (w - v - b)\, dF(v) + b,$$

    with equality whenever $m(\Theta(w)) < 1$; and

    $$U = \max_{w' \in W} \bigl[ m(\Theta(w')) \int_{\underline v}^{\hat V(w')} (w' - v - b)\, dF(v) + b \bigr],$$

    or $U = b$ if $W$ is empty;

- (optimal acceptance) for all $w \ge 0$, $\hat V(w) = w - b$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers, functions and Lebesgue–Stieltjes integrals; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Section II (environment, matching frictions, employment contracts and the acceptance rule (1)) and Definition 1. The source restricts employers to flat-wage contracts in Section II and shows in Section III that this is without loss of generality; the source states that $F$ is differentiable with full support on $[\underline v, \bar v]$, and this page adds the positivity $f > 0$ of the density there, which the monotone hazard rate condition uses; the source does not fix $m(\theta)/\theta$ at $\theta \in \{0, \infty\}$ or $m(\infty)$, and the conventions above are this page's reading; the source takes $U \ge 0$ and sets $U = b$ when $W$ is empty, and this page states the implied $b \ge 0$ explicitly. The equality clause in (optimal application) is the source's complementary slackness between that inequality and $m(\Theta(w)) \le 1$.
