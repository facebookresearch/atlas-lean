# Strong bisimilarity for a π-calculus transition relation

Let $L$ be any relation from π-calculus agents to the transition residuals of the monadic syntax. Write $P\xrightarrow{\alpha}_L P'$ if $L$ relates $P$ to the residual represented by $(\alpha,P')$; thus the notation applies to every representative of a bound-output residual.

A strong bisimulation for $L$ is a symmetric binary relation $R$ on agents with the following property. Whenever $(P,Q)\in R$ and $P\xrightarrow{\alpha}_L P'$ with $\operatorname{bn}(\alpha)\cap\operatorname{fn}(Q)=\varnothing$, there is an agent $Q'$ such that $Q\xrightarrow{\alpha}_L Q'$ and $(P',Q')\in R$. Write $P\mathrel{\dot\sim_L}Q$ if some strong bisimulation for $L$ relates $P$ and $Q$.

## Depends on

- [Transition syntax of the monadic π-calculus](pi-calculus-transition-syntax.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §5.1, p. 31 (π-calculus strong bisimulation).
