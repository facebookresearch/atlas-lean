# Equilibrium regimes of the constant-influx normal–tumour competition model

Let

$$N'=r_N-\mu_NN-\beta_1NA,\qquad A'=r_AA\Bigl(1-\frac{A}{K_A}\Bigr)-\beta_3NA-(\mu_A+\epsilon_A)A$$

with $r_N,\mu_N,r_A,K_A,\beta_1,\beta_3>0$, $\mu_A,\epsilon_A\ge0$ and $l_A=r_A-(\mu_A+\epsilon_A)>0$, states $x=(N,A)$, and the nonnegative quadrant $Q=\{x \mid x\ge0\}$. Let

$$\beta_1^{th}=\frac{\mu_Nr_A}{l_AK_A},\qquad \beta_3^{th}=\frac{\mu_N}{r_N}l_A,\qquad \eta=\frac{r_Ar_N(\beta_3-\beta_3^{th})}{K_Al_A^2},\qquad \beta_{1,\Delta}^{th}=\beta_1^{th}+2\eta+2\sqrt{\eta(\beta_1^{th}+\eta)};$$

let $P_0=(r_N/\mu_N,0)$ and $P_i=(r_N/(\mu_N+\beta_1A_i),A_i)$, where $A_1\le A_2$ are the roots of $aA^2+bA+c=0$ with $a=\beta_1r_A/K_A$, $b=l_A(\beta_1^{th}-\beta_1)$ and $c=r_N(\beta_3-\beta_3^{th})$.

A forward solution has two-sided derivative given by the field at every $t\ge0$. A point is locally asymptotically stable if it is Lyapunov stable and attracts every forward solution that starts close enough to it; its basin is the set of initial states from which every forward solution converges to it; it is globally asymptotically stable on a set $S$ if it is locally asymptotically stable and $S$ lies in its basin.

1. (Cure.) If $\beta_3>\beta_3^{th}$ and $\beta_1<\beta_{1,\Delta}^{th}$, then $P_0$ is the only equilibrium in $Q$, and it is globally asymptotically stable on $Q$.
2. (Bistability.) If $\beta_3>\beta_3^{th}$ and $\beta_1>\beta_{1,\Delta}^{th}$, then $0<A_1<A_2$, the equilibria in $Q$ are exactly $P_0$, $P_1$ and $P_2$, $P_0$ and $P_2$ are locally asymptotically stable, and $P_1$ is a saddle (its Jacobian has negative determinant). Its stable set $W=\operatorname{basin}(P_1)\cap Q$ is the separatrix between the basins of $P_0$ and $P_2$: every state of $Q$ lies in the basin of one of the three equilibria; the basins of $P_0$ and $P_2$ are relatively open in $Q$; $W$ is the set of points of $Q$ in the closure of both of them; and $W$ is a curve through $P_1$, the image of an interval $I$ having $0$ in its interior under a map $\gamma$ continuous and injective on $I$ with $\gamma(0)=P_1$.
3. (Cancer.) If $\beta_3<\beta_3^{th}$, then the equilibria in $Q$ are exactly $P_0$ and $P_2$, and $P_2$ is globally asymptotically stable on the states of $Q$ with $A>0$.

## Sources

- A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights from a toy model*, arXiv:1604.08921 (2016), Section 3.1 (cases I–III) and Section 3.3, Theorem 1. <https://doi.org/10.48550/arXiv.1604.08921>
