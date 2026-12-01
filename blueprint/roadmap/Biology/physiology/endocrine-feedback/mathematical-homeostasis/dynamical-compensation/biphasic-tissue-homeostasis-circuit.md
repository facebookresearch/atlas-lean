# Biphasic tissue-homeostasis circuit

In a tissue-homeostasis circuit, a cell mass $Z$ adjusts its growth rate to an input $y$ that the cells themselves control. The biphasic instance below has negative net growth at low and high $y$ and positive net growth in between. At its resident stable steady state, rare mutants with sufficiently strong over-reading are selected against, while mild over-readers can have a growth advantage.

**Definition.** A *tissue-homeostasis circuit* is the system

$$\dot Z=Z\bigl(\lambda_+(y)-\lambda_-(y)\bigr)=Z\,\lambda(y),\qquad \dot y=\mu\,(M-Zy),$$

where $Z\ge0$ is the cell mass, $y>0$ the input, $\lambda_+$ and $\lambda_-$ the $y$-dependent proliferation and removal rates, and $M,\mu>0$ constants. Here the cells increase the removal of $y$, so steady states with $Z>0$ satisfy $\lambda(y_{st})=0$ and $Z_{st}y_{st}=M$. The source simulates two instances:

- *monophasic*: $\lambda_+(y)=y/10$ and $\lambda_-(y)=0.5$, so $\lambda$ is increasing in $y$;
- *biphasic*: $\lambda_+(y)=\dfrac{4.8}{1+(7/y)^5}$ and $\lambda_-(y)=\dfrac{6}{1+(8/y)^5}+0.1$, so $\lambda$ is negative at low and high $y$ and positive in between, with two zeros; since the cells reduce $y$, the lower zero is the stable steady state $y_{ST}$ and the upper one, $y_{UST}>y_{ST}$, is unstable;

with $M=25$ and $\mu=0.25$. Solutions start with $Z(0)\ge0$ and $y(0)>0$ (a restriction this page makes; see Expansion). A *sensing mutant* with a $k$-fold misreading of $y$, $k>0$, is a second population with

$$\dot Z_{mut}=Z_{mut}\,\lambda(ky),\qquad \dot y=\mu\bigl(M-(Z+Z_{mut})y\bigr).$$

## Context

The source simulated a fourfold sensing mutant, $k=4$, which takes over the monophasic instance and is eliminated from the biphasic one. For a rare mutant at the biphasic resident equilibrium, the equations give the growth rate $\lambda(k y_{ST})$: it is positive when $1<k<y_{UST}/y_{ST}$ and negative when $k>y_{UST}/y_{ST}$ (a page-derived consequence of the displayed sign pattern). Thus the fourfold example does not establish suppression of every over-reader. The source also notes that selection is frequency-dependent. Its simulations show a second, unstable steady state and collapse toward $Z=0$ for some initial conditions with small $Z$ or large $y$; it proposes this tradeoff as a mechanism behind glucotoxicity in pancreatic $\beta$ cells. Those simulation and biological interpretations are not general theorems.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition with the source's simulated instances. The source describes the biphasic class qualitatively (the growth rate increasing at low and decreasing at high $y$) and gives no general definition beyond these instances, so no general biphasic class is defined here. The biphasic rates are undefined at $y=0$, so the state space is $y>0$; it is forward invariant, since $\dot y\to\mu M>0$ as $y\to0^+$. The restriction $y(0)>0$ and the condition $k>0$ are this page's.

## Sources

- O. Karin and U. Alon, "Biphasic response as a mechanism against mutant takeover in tissue homeostasis circuits", *Molecular Systems Biology* 13(6) (2017), <https://doi.org/10.15252/msb.20177599>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5488663/> (MathML displays): Results, Figure 1 and Figure EV1 descriptions; Materials and Methods, "Circuits with monophasic and biphasic control", Eqs. (5)–(12), and "Mutant invasion simulation", Eqs. (13)–(14).
