
# Stole–Zwiebel wage equation

A firm with $n > 0$ workers, aggregate state $p > 0$ and idiosyncratic productivity $x > 0$ produces $p x F(n)$, where $F \colon (0, \infty) \to \mathbb R$ is twice differentiable with $F' > 0$ and $F'' \le 0$. Hiring goes through vacancies that cost $c \ge 0$ each and are filled with probability $q \in (0, 1)$; unemployed workers find a job with probability $f \in [0, 1]$ and have flow value $b$; the discount factor is $\beta \in (0, 1)$, and workers' bargaining power is $\eta \in (0, 1]$. Wages are set by Stole–Zwiebel bargaining, Nash bargaining over the marginal surplus with each worker treated as marginal.

A differentiable wage schedule $w \colon (0, \infty) \to \mathbb R$, $n \mapsto w(n)$, for given $(p, x)$ *solves the Stole–Zwiebel wage equation* if

$$w(n) = \eta \Bigl[ p x F'(n) - w'(n)\, n + \beta f \frac{c}{q} \Bigr] + (1 - \eta)\, b \quad \text{for all } n > 0,$$

and it satisfies the *boundary condition* $\lim_{n \to 0^+} w(n)\, n = 0$ on the wage bill.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers and differentiable functions; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment flows", *American Economic Journal: Macroeconomics* 5(1):1–48, 2013, <https://doi.org/10.1257/mac.5.1.1> (version read: the peer-reviewed version in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf>): Section I (the firm's problem and Stole–Zwiebel bargaining), equation (9) and footnote 16 (the boundary condition). The source derives equation (9) from the bargaining problem in its Proposition 1, under its Assumption 1 on the class of wage bargains and using its Proposition 2, whose proof is in an online appendix; that derivation is not stated here.
