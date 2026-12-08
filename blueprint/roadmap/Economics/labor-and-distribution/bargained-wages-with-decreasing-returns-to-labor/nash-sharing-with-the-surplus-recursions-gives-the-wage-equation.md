
# Nash sharing with the surplus recursions gives the Stole–Zwiebel wage equation

Let $\eta \in (0, 1)$, $\beta \in (0, 1)$, $c \ge 0$, $q \in (0, 1)$, $f \in [0, 1]$, and $b, M, T, I, U' \in \mathbb R$. Here $M$ stands for the marginal product $p x F'(n)$, $T$ for the expected hiring cost saved, $\int_{R_v(n)}^\infty \frac{c}{q}\, dG(x' \mid x)$, and $I$ for the expected marginal surplus in the freeze region, $\int_{R(n)}^{R_v(n)} J(n, x')\, dG(x' \mid x)$. Suppose real numbers $w$, $w_n$, $n$, $J$, $W$ and $\Upsilon$ satisfy

$$J = M - w - w_n n + \beta T + \beta I, \qquad \Upsilon = b + \beta U' + \beta f \frac{\eta}{1 - \eta} \frac{c}{q},$$

$$W = w + \beta U' + \beta \frac{\eta}{1 - \eta} T + \beta \frac{\eta}{1 - \eta} I, \qquad (1 - \eta)(W - \Upsilon) = \eta J.$$

Then

$$w = \eta \Bigl[ M - w_n n + \beta f \frac{c}{q} \Bigr] + (1 - \eta)\, b.$$

## Expansion

Statement prerequisites:

None: the statement is about real numbers satisfying four equations; it uses no other page of the graph.

Proof prerequisites:

The proof is algebra; it cites no outside theorem. Subtracting the second equation from the third gives

$$W - \Upsilon = w - b + \beta \frac{\eta}{1 - \eta} (T + I) - \beta f \frac{\eta}{1 - \eta} \frac{c}{q}.$$

Multiplying by $1 - \eta$ and using the sharing equation and the first equation gives

$$(1 - \eta)(w - b) + \beta \eta (T + I) - \beta \eta f \frac{c}{q} = \eta (M - w - w_n n) + \beta \eta (T + I).$$

The terms $\beta \eta (T + I)$ cancel, and collecting $w$ gives $w = \eta (M - w_n n) + \beta \eta f c / q + (1 - \eta) b$, which is the claim.

## Sources
- M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment flows", *American Economic Journal: Macroeconomics* 5(1):1–48, 2013, <https://doi.org/10.1257/mac.5.1.1> (version read: the peer-reviewed version in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf>): the proof of Proposition 1 in the Mathematical Appendix, equations (A1), (A3), (A5), (A6) and (A7). This page isolates the final algebraic step: it takes the three recursions at one $(n, x)$ as hypotheses, with the integrals written as the numbers $T$ and $I$.
