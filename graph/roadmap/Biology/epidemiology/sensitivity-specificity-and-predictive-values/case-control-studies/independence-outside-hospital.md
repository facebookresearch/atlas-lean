# Independence outside the hospital under separate admission mechanisms

**Lemma (Snoep et al., Figure 2).** On a probability space $(\Omega,\mathcal F,P)$, let $D_1,D_2,H_1,H_2,H$ be $\{0,1\}$-valued random variables. For $i\in\{1,2\}$, let $D_i$ indicate disease $i$ and $H_i$ indicate hospitalization through the mechanism specific to that disease. Let $H=\max(H_1,H_2)$ indicate overall hospitalization, so $H=1$ exactly when at least one of $H_1,H_2$ is $1$. Assume that $(D_1,H_1)$ and $(D_2,H_2)$ are independent under $P$, expressing the separation of the two branches in Figure 2. If $P(H=0)>0$, then $D_1$ and $D_2$ are independent conditional on $H=0$.

**Proof.** The event $\{H=0\}$ is $\{H_1=0,H_2=0\}$. By independence of the pairs, its probability is $P(H_1=0)P(H_2=0)$, so both factors are positive. For any $d_1,d_2\in\{0,1\}$, the same independence factors the numerator of the conditional probability:

$$
\begin{aligned}
P(D_1=d_1,D_2=d_2\mid H=0)
&=\frac{P(D_1=d_1,H_1=0)P(D_2=d_2,H_2=0)}{P(H_1=0)P(H_2=0)}\\
&=P(D_1=d_1\mid H_1=0)P(D_2=d_2\mid H_2=0).
\end{aligned}
$$

Summing over the other disease's two values gives $P(D_i=d_i\mid H=0)=P(D_i=d_i\mid H_i=0)$ for each $i\in\{1,2\}$. Thus the joint conditional probability factors into the two marginals conditional on $H=0$.

By contrast, $H=1$ only requires at least one of the two mechanisms to lead to hospitalization. For the admitted stratum under an independent-causes model, see [The odds ratio among admitted persons, two diseases](berkson-bias/hospital-odds-ratio.md).

## Sources

- J. D. Snoep, A. Morabia, S. Hernández-Díaz, M. A. Hernán and J. P. Vandenbroucke, Commentary: A structural approach to Berkson's fallacy and a guide to a history of opinions about it, Int. J. Epidemiol. 43 (2014), 515–521. <https://doi.org/10.1093/ije/dyu026>. “Disease-disease associations: Berkson’s fallacy,” subsection “Structure,” Figure 2 and the paragraphs immediately before and after it.
