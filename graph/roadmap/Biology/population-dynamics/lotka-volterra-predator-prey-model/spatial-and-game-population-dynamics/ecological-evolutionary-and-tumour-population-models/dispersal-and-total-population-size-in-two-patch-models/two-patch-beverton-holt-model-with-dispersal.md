# Two-patch Beverton–Holt model with symmetric dispersal

Let $r_A,r_B>1$ be real growth factors and $K_A,K_B>0$ real carrying capacities. For $i\in\{A,B\}$ put $\xi_i=(r_i-1)/K_i$. The Beverton–Holt recruitment function of patch $i$ is

$$f_i(N)=\frac{r_i K_i N}{K_i+(r_i-1)N}=\frac{r_iN}{1+\xi_iN},\qquad N\in\mathbb R,$$

where division by zero gives zero. For any $\delta\in\mathbb R$, one step sends $(N_{A,t},N_{B,t})\in\mathbb R^2$ to $(N_{A,t+1},N_{B,t+1})$ by

$$N_{A,t+1}=(1-\delta)f_A(N_{A,t})+\delta f_B(N_{B,t}),\qquad N_{B,t+1}=(1-\delta)f_B(N_{B,t})+\delta f_A(N_{A,t}).$$

In the population model the populations are nonnegative and $\delta\in[0,1]$. Growth precedes dispersal: a fraction $\delta$ of each grown population moves to the other patch. Thus $\delta=0$ means isolated patches, $\delta=1/2$ equalizes the two patches after one step (perfect mixing), and $\delta=1$ exchanges the two grown populations. Each $f_i$ has $K_i$ as its unique positive fixed point.

## Remarks

The source's claims beyond the statement above.

**Global convergence (Lemma 1).** Assume $1<r_B\le r_A$. For each $\delta\in[0,1]$ the system has a unique fixed point $(N_A(\delta),N_B(\delta))$ in the open positive quadrant $(0,\infty)^2$, and

$$\lim_{t\to\infty}(N_{A,t},N_{B,t})=(N_A(\delta),N_B(\delta))$$

for every initial condition in $[0,\infty)^2\setminus\{(0,0)\}$ when $0<\delta<1$, and for every initial condition in $(0,\infty)^2$ when $\delta\in\{0,1\}$. The restriction at the endpoints is needed: from $(K_A,0)$ the orbit is fixed at $(K_A,0)$ when $\delta=0$ and alternates between the two axes when $\delta=1$, through $(0,K_A)$ and then $(f_B(K_A),0)$, so neither converges to the positive fixed point. (The source's Lemma 1 states the broad version; its recurrence gives these counterexamples.)

**Neutrality for equal capacities (Lemma 2).** If in addition $K_A=K_B$, then $N_A(\delta)+N_B(\delta)=K_A+K_B$ for every $\delta\in(0,1]$: dispersal does not change the asymptotic total population size.

The companion article on the [dispersal response of total size](dispersal-response-of-total-size-in-the-beverton-holt-two-patch-model.md) classifies the shape of $H(\delta)=N_A(\delta)+N_B(\delta)-(K_A+K_B)$ as a function of $\delta$ when $K_A\ne K_B$.

## Sources

- C. Grumbach, F. N. Reurik, J. Segura et al., *The effect of dispersal on asymptotic total population size in discrete- and continuous-time two-patch models*, Journal of Mathematical Biology (2023), <https://doi.org/10.1007/s00285-023-01984-8> (PMCID: PMC10514157). Equations (1)–(2), Section 3.1, Lemmas 1 and 2 (proofs in Appendix A.1).
