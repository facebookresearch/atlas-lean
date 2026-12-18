# Biphasic tissue-homeostasis circuit

In a tissue-homeostasis circuit, a cell mass $Z$ adjusts its growth rate to an input $y$ that the cells themselves control.

**Definition.** A *tissue-homeostasis circuit* is the system

$$\dot Z=Z\bigl(\lambda_+(y)-\lambda_-(y)\bigr)=Z\,\lambda(y),\qquad \dot y=\mu\,(M-Zy),$$

where $Z\ge0$ is the cell mass, $y>0$ the input, $\lambda_+$ and $\lambda_-$ the $y$-dependent proliferation and removal rates, and $M,\mu>0$ constants. In its Figure 1 simulations the source uses two instances:

- *monophasic*: $\lambda_+(y)=y/10$ and $\lambda_-(y)=0.5$;
- *biphasic*: $\lambda_+(y)=\dfrac{4.8}{1+(7/y)^5}$ and $\lambda_-(y)=\dfrac{6}{1+(8/y)^5}+0.1$;

with $M=25$ and $\mu=0.25$. Solutions are taken on an interval $[0,T]$, $T>0$, with one-sided derivatives at its ends, and have $Z\ge0$ and $y>0$ throughout, including at $t=0$. A *sensing mutant* with a $k$-fold misreading of $y$, $k>0$, is a second population, of mass $Z_{mut}\ge0$, with

$$\dot Z_{mut}=Z_{mut}\,\lambda(ky),\qquad \dot y=\mu\bigl(M-(Z+Z_{mut})y\bigr).$$

## Remarks

The source's claims beyond the statement above. After Eq. (12) (Materials and Methods): the equation says that Z raises y's degradation rate, so that at steady state $Z_{st} y_{st} = M$. On the biphasic circuit (Results): since the biphasic response curve has two zero crossings, it creates an additional fixed point, which is unstable, marked in white in Fig 1 E and F; the fixed point that is stable (full black circle) persists, and the circuit is able to keep the concentration of cells constant despite slight fluctuations near it. In the legend of Figure 1, of a mutant with a strong activation of the sensing of $y$: in the monophasic circuit, the mutant is selectively advantaged and comes to dominate the population; in the biphasic circuit, it is selectively disadvantaged and so is eliminated. (Results): mutants whose response to y is strongly inactivated, or strongly activated, are therefore less fit (Fig 1 H).

## Sources

- O. Karin and U. Alon, "Biphasic response as a mechanism against mutant takeover in tissue homeostasis circuits", *Molecular Systems Biology* 13(6) (2017), <https://doi.org/10.15252/msb.20177599>; open-access published version: Results, the sections on sensing mutants and on biphasic control, and the descriptions of Figure 1 and Figures EV1–EV2; Materials and Methods, "Circuits with monophasic and biphasic control", Eqs. (5)–(12), and "Mutant invasion simulation", Eqs. (13)–(14).
