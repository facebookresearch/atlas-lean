# Inverse score-gap moments bound the bipartite ranking projection variance

**Lemma (Clémençon–Lugosi–Vayatis, §5.1, Proposition 7, tie-free scoring case).** Let $Z=(X,Y)$ and $Z'=(X',Y')$ be independent with the same law on $\mathcal X\times\{-1,1\}$, and put $\eta(x)=\mathbb P(Y=1\mid X=x)$. For a measurable score $s:\mathcal X\to\mathbb R$ with $\mathbb P(s(X)=s(X'))=0$, define $r_s(x,x')=2\mathbf 1\{s(x)\ge s(x')\}-1$. Let $q_s(Z,Z')$ be the difference between the pairwise error indicators $\mathbf 1\{(Y-Y')r_s(X,X')<0\}$ and $\mathbf 1\{(Y-Y')r_\eta(X,X')<0\}$. Define the excess risk $\Delta(s)=\mathbb E q_s(Z,Z')$ and its centered first projection $h_s(z)=\mathbb E q_s(z,Z')-\Delta(s)$. If $0<\alpha<1$ and, for some finite $C$, every $x\in\mathcal X$ satisfies

$$
\mathbb E_{X'}|\eta(x)-\eta(X')|^{-\alpha}\le C,
$$

then $\operatorname{Var}(h_s(Z))\le C\Delta(s)^\alpha$.

Write $D=|\eta(X)-\eta(X')|$ and let $A$ be the event that the two scores $s$ and $\eta$ order the pair in opposite directions. The inverse-moment condition excludes ties in $\eta$ almost surely. Example 1 gives $\Delta(s)=\mathbb E[D\mathbf 1_A]$. The conditional mean of $q_s$ is bounded in absolute value by $\mathbb P(A\mid X)$, since the two pairwise losses agree outside $A$. Conditional Cauchy–Schwarz with the weights $D^{\alpha/2}$ and $D^{-\alpha/2}$ bounds $\mathbb E[\mathbb P(A\mid X)^2]$ by $C\mathbb E[D^\alpha\mathbf 1_A]$. Jensen's inequality bounds the latter by $C\Delta(s)^\alpha$.

## Depends on

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), §2, Example 1, p. 848 (bipartite score representation, excess-risk identity, and tie-free setting); §4, pp. 851–852 (excess-loss projection); §5.1, equation (5.2) and Proposition 7 with its proof, pp. 856–857. <https://doi.org/10.1214/009052607000000910>
