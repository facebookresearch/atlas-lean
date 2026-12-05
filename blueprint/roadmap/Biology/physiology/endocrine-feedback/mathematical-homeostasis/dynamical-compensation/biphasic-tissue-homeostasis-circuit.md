# Biphasic tissue-homeostasis circuit

In a tissue-homeostasis circuit, a cell mass $Z$ adjusts its growth rate to an input $y$ that the cells themselves control.

**Definition.** A *tissue-homeostasis circuit* is the system

$$\dot Z=Z\bigl(\lambda_+(y)-\lambda_-(y)\bigr)=Z\,\lambda(y),\qquad \dot y=\mu\,(M-Zy),$$

where $Z\ge0$ is the cell mass, $y>0$ the input, $\lambda_+$ and $\lambda_-$ the $y$-dependent proliferation and removal rates, and $M,\mu>0$ constants. In its Figure 1 simulations the source uses two instances:

- *monophasic*: $\lambda_+(y)=y/10$ and $\lambda_-(y)=0.5$;
- *biphasic*: $\lambda_+(y)=\dfrac{4.8}{1+(7/y)^5}$ and $\lambda_-(y)=\dfrac{6}{1+(8/y)^5}+0.1$;

with $M=25$ and $\mu=0.25$. Solutions start with $Z(0)\ge0$ and $y(0)>0$. A *sensing mutant* with a $k$-fold misreading of $y$, $k>0$, is a second population with

$$\dot Z_{mut}=Z_{mut}\,\lambda(ky),\qquad \dot y=\mu\bigl(M-(Z+Z_{mut})y\bigr).$$

## Remarks

Background from the source, not part of the definition.

In the biphasic instance, net growth is negative at low and high $y$ and positive in between. From simulations of these instances, the source argues that such control eliminates mutants that misread $y$ strongly, while mutants with a mild misreading can still have a growth advantage; no general result of this kind is stated here.

Here the cells increase the removal of $y$, so steady states with $Z>0$ satisfy $\lambda(y_{st})=0$ and $Z_{st}y_{st}=M$.

In the monophasic instance $\lambda$ is increasing in $y$.

In the biphasic instance $\lambda$ is negative at low and high $y$ and positive in between; the source states that this biphasic curve crosses zero twice, with the stable steady state at $y=y_{ST}$ and an unstable fixed point at $y_{UST}>y_{ST}$.

## Context

The source simulated a fourfold sensing mutant, $k=4$, which takes over the monophasic instance and is eliminated from the biphasic one. From these simulations and the shape of the biphasic growth curve, it argues that biphasic control avoids invasion by mutants with strong activation or inactivation of sensing, that mutants whose misread level of the normal signal $y_{ST}$ lies between $y_{ST}$ and $y_{UST}$ have a growth advantage, and that selection is frequency-dependent: a mutant that arises at high enough frequency can shift $y$ to a level that it misreads as $y_{ST}$. Its simulations show a second, unstable steady state and collapse toward $Z=0$ for some initial conditions with small $Z$ or large $y$; it proposes this tradeoff as a mechanism behind glucotoxicity in pancreatic $\beta$ cells. These are simulation findings and interpretations for the simulated instances, not theorems for other rates or parameters.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition with the source's simulated instances. The source describes the biphasic class qualitatively (the growth rate increasing at low and decreasing at high $y$) and gives no general definition beyond these instances, so no general biphasic class is defined here. The biphasic rates are defined for $y>0$; the conditions $y(0)>0$ and $k>0$ are taken here.

## Sources

- O. Karin and U. Alon, "Biphasic response as a mechanism against mutant takeover in tissue homeostasis circuits", *Molecular Systems Biology* 13(6) (2017), <https://doi.org/10.15252/msb.20177599>; open-access published version: Results, the sections on sensing mutants and on biphasic control, and the descriptions of Figure 1 and Figures EV1–EV2; Materials and Methods, "Circuits with monophasic and biphasic control", Eqs. (5)–(12), and "Mutant invasion simulation", Eqs. (13)–(14).
