
# Nash sharing and the first-order conditions reduce the worker recursions

Let $\eta \in (0, 1)$, $\beta \in (0, 1)$, $c \ge 0$, $q \in (0, 1)$, $f \in [0, 1]$ and $b, \Upsilon' \in \mathbb R$. Let $G$ be a probability distribution function on $[0, \infty)$, and let $0 \le R \le R_v$ be thresholds. Let $J$ and $W$ be functions of next period's productivity $x'$ on $[R, R_v]$, $W^s$ a function on $[0, R)$ and $W^h$ a function on $(R_v, \infty)$, all integrable against $dG$ on the ranges used below. Here $W^h(x')$ is a worker's value in a firm that hires at $x'$, $W(x')$ the value in a firm that freezes employment, $W^s(x')$ the value of a worker retained by a firm that sheds workers, and $J(x')$ the marginal surplus of a freezing firm. Assume:

- (sharing in hiring firms) $W^h(x') - \Upsilon' = \frac{\eta}{1 - \eta} \frac{c}{q}$ for $x' > R_v$, the first-order condition of a hiring firm making its marginal surplus $c/q$;
- (sharing in shedding firms) $W^s(x') = \Upsilon'$ for $x' < R$, the first-order condition of a shedding firm making its marginal surplus $0$;
- (sharing in freezing firms) $W(x') - \Upsilon' = \frac{\eta}{1 - \eta} J(x')$ for $R \le x' \le R_v$.

Then:

1. for every probability measure $\nu$ on $(R_v, \infty)$, a value of unemployment

    $$\Upsilon = b + \beta \Bigl[ (1 - f) \Upsilon' + f \int W^h\, d\nu \Bigr]$$

    satisfies

    $$\Upsilon = b + \beta \Upsilon' + \beta f \frac{\eta}{1 - \eta} \frac{c}{q};$$

2. for every $\tilde s \in [0, 1]$, a value of employment

    $$W_0 = w + \beta \Bigl[ \int_0^R \bigl( \tilde s \Upsilon' + (1 - \tilde s) W^s \bigr)\, dG + \int_R^{R_v} W\, dG + \int_{R_v}^\infty W^h\, dG \Bigr]$$

    satisfies

    $$W_0 = w + \beta \Upsilon' + \beta \frac{\eta}{1 - \eta} \int_{R_v}^\infty \frac{c}{q}\, dG + \beta \frac{\eta}{1 - \eta} \int_R^{R_v} J\, dG.$$

## Depends on

None: the statement is about real numbers, a distribution function and integrals; it uses no other page of the graph.

## Proof depends on

The proof is integration of the three sharing identities; it cites no outside theorem. *Part 1.* By hiring-firm sharing, $W^h = \Upsilon' + \frac{\eta}{1 - \eta} \frac{c}{q}$ on $(R_v, \infty)$, and $\nu$ has total mass $1$, so $\int W^h\, d\nu = \Upsilon' + \frac{\eta}{1 - \eta} \frac{c}{q}$. Substituting this gives the claim. *Part 2.* On $[0, R)$, the integrand is $\tilde s \Upsilon' + (1 - \tilde s) \Upsilon' = \Upsilon'$ by shedding-firm sharing. On $[R, R_v]$ it is $\Upsilon' + \frac{\eta}{1 - \eta} J$, and on $(R_v, \infty)$ it is $\Upsilon' + \frac{\eta}{1 - \eta} \frac{c}{q}$. Since $G$ puts total mass $1$ on $[0, \infty)$, the three $\Upsilon'$ terms sum to $\Upsilon'$, and the remaining terms are those of the claim.

## Sources
- M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment flows", *American Economic Journal: Macroeconomics* 5(1):1–48, 2013, <https://doi.org/10.1257/mac.5.1.1> (version read: the peer-reviewed version in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf>): the proof of Proposition 1 in the Mathematical Appendix, the steps from (A2) to (A3) and from (A4) to (A5). The source writes the unemployed worker's average over hiring firms as

    $$\int_0^\infty \int_{R_v(n)}^\infty \frac{W(R_v^{-1}(x'), x')}{1 - G(R_v(n))}\, dG\, dH(n);$$

    this page takes any probability measure $\nu$ for that average, which covers that form when $G(R_v(n)) < 1$ and $H$ is a probability distribution. The sharing identities are the source's uses of Nash sharing with the first-order conditions $J = c/q$ in hiring firms and $J = 0$ in shedding firms.
