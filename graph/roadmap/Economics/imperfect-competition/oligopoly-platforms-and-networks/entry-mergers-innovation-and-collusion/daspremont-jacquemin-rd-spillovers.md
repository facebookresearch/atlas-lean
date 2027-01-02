# d'Aspremont-Jacquemin cooperative R&D with spillovers

In a two-stage Cournot duopoly where each firm's cost-reducing research spills over to its rival at rate beta, firms that coordinate research but compete in output invest more than independent firms exactly when the spillover exceeds one half.

**Setting.** Inverse demand $P(Q)=a-bQ$ with $a,b>0$. Firm $i$'s unit cost is $c_i=A-x_i-\beta x_j$ with $0<A<a$ and $\beta\in[0,1]$; research costs $\gamma x_i^2/2$ with $\gamma>0$. Stage 1: research levels $x_i\ge 0$; stage 2: Cournot quantities. Assume

$$
4.5\,b\gamma>\max\{(2-\beta)^2,(1+\beta)^2,9(1-\beta)^2\},
$$

and that equilibrium unit costs are nonnegative. Research levels are restricted to an interval $[0,\bar x]$ that contains $x^N$ and $x^C$ below and on which all unit costs and the interior stage-2 outputs are nonnegative, so that the interior Cournot formulas apply to every deviation. Without this restriction corners have to be treated: for $\beta=0$, $a=2$, $A=b=1$ and $\gamma=3$, the interior formula at $x_i=0$, $x_j=2$ gives the output $q_i=-1/3$ instead of zero.

**Theorem (d'Aspremont and Jacquemin 1988).** The symmetric subgame-perfect research levels are, without and with research cooperation,

$$
x^N=\frac{(2-\beta)(a-A)}{4.5\,b\gamma-(2-\beta)(1+\beta)},\qquad x^C=\frac{(1+\beta)(a-A)}{4.5\,b\gamma-(1+\beta)^2},
$$

and $x^C>x^N$ if and only if $\beta>1/2$, with equality at $\beta=1/2$.

## Depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

None.

## Proof

Stage-2 outputs are $q_i=[(a-A)+(2-\beta)x_i+(2\beta-1)x_j]/(3b)$ and profits $bq_i^2$. The independent first-order condition $\tfrac23(2-\beta)q_i=\gamma x_i$ and the joint one $\tfrac23[(2-\beta)q_i+(2\beta-1)q_j]=\gamma x_i$, at symmetric points, give the formulas; the bound on $4.5b\gamma$ makes both stage-1 problems strictly concave and both denominators positive. Cross-multiplying, $x^C-x^N$ has the sign of $4.5b\gamma(2\beta-1)$.

## Sources

- Claude d'Aspremont and Alexis Jacquemin, Cooperative and noncooperative R&D in duopoly with spillovers, American Economic Review 78(5) (1988), 1133-1137.
- Related record: [Cooperative agreements in R&D and European antitrust policy, European Economic Review 32 (1988), 551-560](https://doi.org/10.1016/0014-2921(88)90202-4)
