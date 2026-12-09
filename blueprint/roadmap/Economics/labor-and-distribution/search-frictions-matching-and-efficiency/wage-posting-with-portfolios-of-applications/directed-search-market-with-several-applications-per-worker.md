
# Directed search market with several applications per worker

Let $b>0$ be the worker mass and let $N\ge 1$ be the number of applications per worker.
Workers and one-vacancy firms have Lebesgue measure on $[0,b]$ and $[0,1]$, respectively.
Firms post a measurable wage profile with values in $[0,1]$. Let $F$ be the resulting wage
distribution and $W$ its support. After observing the postings, each worker uses the same
mixed strategy to apply to $N$ distinct firms; those firms may post equal wages. The law of
the application wages depends only on $F$. Relabelling firms by a measurable, measure-preserving
bijection with measurable inverse relabels the applications in the same way.

For a wage $w$, let $\lambda(w)$ be its nonnegative queue length. The queue is integrable
over firms. For every measurable set of firms, its integrated queue equals $b$ times the
expected number of one worker's applications to that set. Mark each application by the
worker's entire wage portfolio and the index of that application. The law of this marked
profile varies measurably with the firm's wage. Weighting that law by the firm's queue
and integrating over firms gives the incoming marked application flow, on every measurable
set of firm–mark pairs. At $w\in W$ the tagged wage is $w$ and all portfolio wages lie in $W$
almost surely under this law.

For $w\in W$, arrivals are Poisson with mean $\lambda(w)$. A firm receiving applications
offers its vacancy to one uniformly chosen applicant; it makes no offer if there are none.
The probability of receiving any application is $q(w)=1-e^{-\lambda(w)}$. A tagged applicant
faces a Poisson number of other applicants with that mean. Its offer probability is
$p(w)=(1-e^{-\lambda(w)})/\lambda(w)$ for $\lambda(w)>0$, and $p(w)=1$ for $\lambda(w)=0$.

For a portfolio of wages in $W$, offers are independent Bernoulli draws with their respective
probabilities. The worker accepts a highest offered wage, uniformly among ties; no offer
means no acceptance. A match produces one unit: the worker gets the wage and the firm gets
the remainder. A worker's expected utility is the expected accepted wage, zero without an
offer. For ordered wages $w_1\le\cdots\le w_N$ it is

$$U(w_1,\ldots,w_N)=\sum_{k=1}^N p(w_k)w_k\prod_{l>k}(1-p(w_l)).$$

For a firm at $w\in W$, draw the marked profile from its applicant-profile law, force the
tagged offer and draw the other offers independently at their portfolio wages. Let $\psi(w)$
be the probability under this law that the worker accepts a different offer. The firm's
expected profit is $q(w)(1-\psi(w))(1-w)$. These conditions define the market data; they
do not impose equilibrium, an off-support deviation rule or an existence assertion.

## Sources

- M. Galenianos and P. Kircher, "Directed search with multiple job applications", Journal of Economic Theory 144(2), 445–471 (2009), https://doi.org/10.1016/j.jet.2008.06.007; accepted manuscript, https://researchonline.lse.ac.uk/id/eprint/29702/, Section 2, equations (1)–(4). The noise-firm construction and the equilibrium notion of Definition 2.1 are outside this definition's scope.
