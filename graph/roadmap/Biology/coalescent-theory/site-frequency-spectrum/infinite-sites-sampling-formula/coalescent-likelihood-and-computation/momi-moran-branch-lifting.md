# Lifting a conditional likelihood along a Moran branch

Use the lookdown conditional sampling law for both likelihoods below. Let $E$ be a split or admixture node of the event tree, fix a sampled count pattern $\mathbf z$ below $E$, and take a segment $v\in K_E$ of finite duration $\tau_v$. Set $a_v=\int_0^{\tau_v}\eta_v(s)^{-1}\,ds$ and assume $a_v<\infty$. Write $n=n_v$ and define the matrix $Q$ with rows and columns indexed by $0,\ldots,n$ by

$$
Q_{ij}=\begin{cases}
-i(n-i), & j=i,\\
\tfrac12 i(n-i), & |j-i|=1,\\
0, & \text{otherwise}.
\end{cases}
$$

Fix counts $\mathbf x_{-v}$ and times $\mathbf t_{-v}$ satisfying the cut bounds on $K_E\setminus\{v\}$. Write $(k,\mathbf x_{-v})$ for insertion of count $k$ at coordinate $v$ and $(s,\mathbf t_{-v})$ for insertion of time $s$ there. For every $k\in\{0,\ldots,n\}$,

$$
\ell_E(\mathbf z\mid(k,\mathbf x_{-v});(\tau_v,\mathbf t_{-v}))
=\sum_{j=0}^{n}[\exp(a_v Q)]_{kj}\,\ell_E(\mathbf z\mid(j,\mathbf x_{-v});(0,\mathbf t_{-v})).
$$

The matrix exponential gives the transition from the older endpoint count $k$ to the younger endpoint count $j$. To compute this transition, the proof uses a quasi-lookdown process that changes copying only among the $n$ lowest labels in $v$, allowing each direction at half the lookdown pair rate. Swapping labels when a higher label copies onto a lower one couples the count paths without changing the counts. Thus the symmetric rates are a proof device, not a change of law between the two likelihoods.

## Depends on

- [Demographic graph with splits and admixture pulses](momi-demographic-graph.md)
- [The event tree of a demographic graph](momi-event-tree.md)
- [Conditional likelihood at an event-tree cut](momi-event-conditional-likelihood.md)

## Proof depends on

None.

## Sources

- J. Kamm, J. Terhorst, R. Durbin and Y. S. Song, "Efficiently inferring the demographic history of many populations with allele count data", J. Amer. Statist. Assoc. 115 (2020), 1472–1487, doi:10.1080/01621459.2019.1635482; bioRxiv doi:10.1101/287268, version posted March 23, 2018, Section 3.2, Lemma 1 and Equation (6), and Appendix A.2.3.
