# Taylor principle in the THANK model

In the [THANK aggregate-demand block](thank-aggregate-demand-block.md), suppose $0 < \lambda < 1$ (so that $\chi$ is defined,
and $s < 1$), $\lambda\chi < 1$, $\sigma > 0$ and $\kappa > 0$, and close the model with the Taylor rule $i_t = \phi\pi_t$,
$\phi \ge 0$, and the static Phillips curve $\pi_t = \kappa c_t$. Write $A = \frac{1-\lambda}{1-\lambda\chi} > 0$. The relations are
the source's log-linear approximation around the stationary equilibrium, taken as exact here. Let $(\Omega, \mathcal F, P)$ with
the filtration $(\mathcal F_t)_{t \in \mathbb N}$ be the model's information structure and $\mathbb E_t = E(\cdot \mid \mathcal F_t)$.

Then equilibrium consumption satisfies $c_t = \nu\,\mathbb{E}_tc_{t+1}$ almost surely for all $t \in \mathbb N$, with

$$\nu = \frac{\delta + \kappa\sigma A}{1 + \phi\kappa\sigma A}.$$

Call the equilibrium *determinate* if $c \equiv 0$ is the only *bounded solution* of this equation, that is, the only adapted
real process with $\sup_t \lVert c_t \rVert_\infty < \infty$ satisfying it almost surely for every $t$. Assume the information
structure admits a *sunspot*: a bounded $\mathcal F_1$-measurable $\eta$ with $\mathbb E(\eta \mid \mathcal F_0) = 0$ and
$P(\eta \ne 0) > 0$.

1. The equilibrium is determinate if and only if $|\nu| < 1$.
2. If $\delta \ge 0$, then $\nu > 0$, so the equilibrium is determinate if and only if $\nu < 1$, that is, if and only if
   $\phi > \phi^* := 1 + (\delta - 1)/(\kappa\sigma A)$.

3. If $\delta \ge 0$, every $\phi > 1$ gives determinacy if and only if $\delta \le 1$, that is, if and only if $\chi \le 1$
   (procyclical or acyclical inequality).

*Proof.* In the aggregate Euler–IS equation $c_t = \delta\mathbb E_tc_{t+1} - \sigma A(i_t - \mathbb E_t\pi_{t+1})$ substitute
$i_t = \phi\pi_t = \phi\kappa c_t$ and $\mathbb E_t\pi_{t+1} = \kappa\mathbb E_tc_{t+1}$ (linearity of conditional expectation):

$$c_t = \delta\mathbb E_tc_{t+1} - \sigma A\phi\kappa c_t + \sigma A\kappa\mathbb E_tc_{t+1}, \qquad\text{so}\qquad (1 + \phi\kappa\sigma A)\,c_t = (\delta + \kappa\sigma A)\,\mathbb E_tc_{t+1},$$

and $1 + \phi\kappa\sigma A > 0$. Part 1 is parts 1 and 2 of the [scalar recursion](../../../../Probability/foundations/conditional-expectation/bounded-solutions-of-a-forward-expectational-recursion/bounded-solutions-of-a-scalar-forward-expectational-recursion.md): $|\nu| < 1$
forces $c \equiv 0$, and $|\nu| \ge 1$ together with the sunspot gives infinitely many bounded solutions. For parts 2 and 3,
$\delta \ge 0$ makes the numerator of $\nu$ positive, so $|\nu| < 1$ means $\nu < 1$, which is
$\delta + \kappa\sigma A < 1 + \phi\kappa\sigma A$, i.e. $\phi > \phi^*$. Every $\phi > 1$ satisfies $\phi > \phi^*$ if and only if
$\phi^* \le 1$, i.e. $\delta \le 1$. Finally, $\lambda = (1-s)/(2-s-h) > 0$ forces $s < 1$, and
$\delta - 1 = (\chi - 1)\frac{1-s}{1-\lambda\chi}$ with $\frac{1-s}{1-\lambda\chi} > 0$, so $\delta \le 1$ if and only if $\chi \le 1$.

## Depends on

- [THANK aggregate-demand block](thank-aggregate-demand-block.md)

## Proof depends on

- [Bounded solutions of a scalar forward expectational recursion (parts 1 and 2)](../../../../Probability/foundations/conditional-expectation/bounded-solutions-of-a-forward-expectational-recursion/bounded-solutions-of-a-scalar-forward-expectational-recursion.md)

## Sources

- F. O. Bilbiie, "Monetary policy and heterogeneity: an analytical framework", *Review of Economic Studies* 92(4):2398–2436, 2025, <https://doi.org/10.1093/restud/rdae066>, Section 3.1: equations (17)–(18) and Proposition 1 with the sentence after it ("the determinacy requirement is that the root $\nu$ be inside the unit circle"), manuscript pp.12–13 (manuscript numbering).
