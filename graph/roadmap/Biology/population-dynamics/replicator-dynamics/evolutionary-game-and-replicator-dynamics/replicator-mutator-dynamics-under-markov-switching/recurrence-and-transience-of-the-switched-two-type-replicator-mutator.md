# Recurrence and transience of the two-type replicator–mutator dynamic with a Markov-switched mutation rate

**Model.** Two types with coordination payoffs $b_{11}=b_{22}=1$, $b_1:=b_{12}\in[0,1)$, $b_2:=b_{21}\in[0,1)$, and type-1 frequency $x\in[0,1]$. For a mutation (behavior-switching) rate $\mu\in[0,1]$ the replicator–mutator dynamic is

$$\dot x = Y_\mu(x) := x\,[b_1+x(1-b_1)]\,(1-\mu-x) + (1-x)\,[1+x(b_2-1)]\,(\mu-x).$$

Fix $0\le\mu_1<\mu_2\le1$ and let $r(t)\in\{1,2\}$ be an independent continuous-time Markov chain with generator $Q=\begin{pmatrix}-q_{12}&q_{12}\\ q_{21}&-q_{21}\end{pmatrix}$, $q_{12},q_{21}>0$. The switched dynamic is the piecewise-deterministic Markov process $Y(t)=(x(t),r(t))$ with $\dot x(t)=Y_{\mu_{r(t)}}(x(t))$; its generator acts on $V(x,i)$, $C^2$ in $x$, by $LV(x,i)=V'(x,i)\,Y_{\mu_i}(x)+q_{ij}\,[V(x,j)-V(x,i)]$, $j\neq i$.

**Statement.** Below, $a_1,a_2,a_3$ are the fixed points for $\mu_1$ and $\hat a$ is the fixed point for $\mu_2$: the zeros of $Y_{\mu_1}$ in $[0,1]$ are exactly $a_1<a_2<a_3$, and the only zero of $Y_{\mu_2}$ in $[0,1]$ is $\hat a$.

Here recurrence with respect to $D\times J$ means that the family of paths is regular, $D$ is a nonempty proper subset of $[0,1]$, and from every $x_0\in(0,1)\setminus D$ and initial regime, almost surely the path reaches $D$ in a regime in $J$ at some time $t\ge0$. Regularity here means that from each interior start and initial regime, the path stays away from both endpoints on each finite time interval almost surely. In item 4, positive recurrence has the same meaning: it adds no finite-mean return-time assertion.

1. *(Boundary repulsion.)* From $x_0\in(0,a_1)$ (resp. $(a_3,1)$) the hitting time of $a_1$ (resp. $a_3$) has finite expectation, and $a_1,a_3$ are stochastically unstable from inside; hence $x(t)$ stays in $(0,1)$ almost surely and all moments of $x(t)$ are bounded uniformly in time (the process is tight).
2. *(Invariant recurrent interval.)* If $b_2>b_1$ and $x_0\in(a_1,\hat a)$, then $\mathbb P_{x_0,i}\big(x(t)\in(a_1,\hat a)\ \forall t\big)=1$ and the process is recurrent in $(a_1,\hat a)$. Symmetrically, if $b_2<b_1$ the interval $(\hat a,a_3)$ is invariant and recurrent.
3. *(Transience.)* If $b_2>b_1$, then for all $q_{12},q_{21}>0$, from every $x_0\in[0,1]$ and either initial regime, almost surely $x(t)<a_2$ for all sufficiently large $t$. No $D\subseteq(a_2,a_3)$ is recurrent with respect to $D\times J$ for any $J\subseteq\{1,2\}$.
4. *(Positive recurrence.)* If $b_2>b_1$, then for all switching rates $q_{12},q_{21}>0$, from every $x_0\in[0,1]$ and either initial regime, almost surely $x(t)\in(a_1,\hat a)$ for all large $t$, and $x(t)$ lies in every interval $(c,d)$ with $a_1\le c<d\le\hat a$ at arbitrarily large times; the process is positive recurrent with respect to each such $(c,d)\times\{1,2\}$ in the sense defined above.
5. *(Symmetric payoffs.)* If $b_1=b_2$, then $\hat a=a_2=\tfrac12$, and for all switching rates $q_{12},q_{21}>0$ and either initial regime: from $x_0\in[0,\tfrac12)$, almost surely $x(t)<\tfrac12$ for all $t\ge0$, $x(t)\in(a_1,\tfrac12)$ for all large $t$, and $x(t)$ lies in every interval $(c,\tfrac12)$ with $c<\tfrac12$ at arbitrarily large times; symmetrically, from $x_0\in(\tfrac12,1]$, almost surely $x(t)>\tfrac12$ for all $t\ge0$, $x(t)\in(\tfrac12,a_3)$ for all large $t$, and $x(t)$ lies in every interval $(\tfrac12,c)$ with $c>\tfrac12$ at arbitrarily large times.

For $b_2>b_1$, item 4 gives eventual confinement to $(a_1,\hat a)$, with visits at arbitrarily large times to each open subinterval. It does not assert convergence to $a_1$.

## Remarks

The source's claims beyond the statement above. For $b_2>b_1$, Vlasic states positive recurrence only for switching rates that make $(a_2,a_3)$ transient (arXiv:2005.00900v1, Theorem 3.19), and claims that for some rates there is $\hat\epsilon>0$ such that, from initial conditions in $(a_2,a_3)$, the process is recurrent in a proper subinterval of $(a_2+\hat\epsilon,a_3)$ (Proposition 3.17). For $b_1=b_2$ the source states that, according to the initial condition, the process eventually evolves in $(a_1,\hat a)$ or in $(\hat a,a_3)$ and is recurrent there (Theorem 3.21).

## Sources

- A. Vlasic, *Markovian Switching of Mutation Rates in Evolutionary Network Dynamics*, International Game Theory Review 23(3) (2021), 2150001, <https://doi.org/10.1142/S0219198921500018>; preprint arXiv:2005.00900v1 (2020), <https://doi.org/10.48550/arXiv.2005.00900>, to which the locators refer.
- Lean, in `Domains.Biology.Dynamics.SwitchedReplicatorMutator`: `boundary_repulsion` and `invariant_recurrent` prove the hitting-time, boundary and invariance parts of items 1 and 2, `transient_of_lt` proves item 3, and `positive_recurrent_of_lt` and `symmetric_payoffs` prove items 4 and 5.
