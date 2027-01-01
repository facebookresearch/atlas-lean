# Sensitivity and density profiles at steady state in the RFMEOD

In the [RFMEOD](ribosome-flow-model-of-extended-objects-with-drop-off.md), take $q=r=1$, $1\leq\ell\leq n$, hopping rates $\lambda_0,\ldots,\lambda_n>0$ and drop-off rates $\alpha_1,\ldots,\alpha_n\geq 0$. Let $e$ denote the [unique steady state](globally-attracting-equilibrium.md) in $H$, let $y=Pe$ be its coverage vector and write $R=(\lambda_n+\alpha_n)e_n$ for its output rate.

**Sensitivity (Propositions 5–6).** Vary one rate at a time, keeping the others fixed and evaluating $R$ at the corresponding steady state. Jain and Gupta state the signs

$$\frac{\partial R}{\partial\alpha_i}<0\quad(1\leq i<n),\qquad \frac{\partial R}{\partial\lambda_i}>0\quad(0\leq i\leq n).$$

The first inequality excludes the last site; the second includes initiation and exit. At $\alpha_i=0$ we read the first derivative as a right derivative, within the allowed range of that rate.

**Homogeneous rates (Proposition 7).** Suppose every $\lambda_i=\lambda$ and every $\alpha_i=\alpha>0$. Then

$$e_i=\left(\frac{\lambda+\alpha}{\lambda}\right)^{n-i}e_n\qquad(n-\ell+1\leq i\leq n).$$

The reader densities decrease strictly from site $1$ to $n$, and coverage decreases strictly from site $\ell$ to $n$:

$$e_i>e_{i+1}\quad(1\leq i<n),\qquad y_i>y_{i+1}\quad(\ell\leq i<n).$$

## Expansion

The steady-state equations balance influx against hopping and drop-off at each site. In the homogeneous case, the last $\ell-1$ balances read $\lambda e_{i-1}=(\lambda+\alpha)e_i$, giving the formula above. For Proposition 5 the authors compare two steady states with different drop-off rates at one site and work backwards from the output to the entry flux (§6, Eqs. (45)–(59)).

## Depends on

- [Ribosome flow model of extended objects with drop-off](ribosome-flow-model-of-extended-objects-with-drop-off.md)
- [Globally attracting equilibrium of extended flow with drop-off](globally-attracting-equilibrium.md)

## Sources

- A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with drop-off phenomenon*, PLOS ONE 17(5) (2022), e0267858, §§4–4.1, Eqs. (21)–(26), Propositions 5–7 and Eqs. (31)–(33); §6, discussion of Propositions 5–7, Eqs. (45)–(71). <https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0267858>
