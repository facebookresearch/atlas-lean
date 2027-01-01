# Scaled two-environment allele-frequency jump model

Fix $0<\bar u<1$, $0<s<1$, and $0<\alpha<1/4$. For each integer $n\ge 1$, set $u_n=\bar u n^{-1/2}$ and $s_n=s n^{-1/2+\alpha}$. From any initial state in $[0,1]\times\{-1,1\}$, define a right-continuous jump process $(P_t^{(n)},Z_t^{(n)})_{t\ge 0}$, where $P_t^{(n)}$ is the frequency of allele $a$ in a population with alleles $a$ and $A$, and $Z_t^{(n)}$ is the environmental sign. Two independent Poisson clocks drive reproduction at rate $n$ and environmental refreshes at rate $n^{2\alpha}$. At each refresh the sign is redrawn uniformly from $\{-1,1\}$, independently of the past, and the frequency does not change. At a reproduction event with pre-event state $(p,z)$, let $I$ be the indicator that the chosen parent carries $a$. Its conditional probability of being $1$ is $(1+s_n)p/(1+s_np)$ when $z=-1$, and $p/(1+s_n(1-p))$ when $z=1$. The frequency becomes $(1-u_n)p+u_nI$ and the sign is unchanged. Between events both coordinates are constant.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge, and A. Klimek, "The spatial Lambda-Fleming-Viot process with fluctuating selection", Electronic Journal of Probability 26 (2021), article 25, doi:10.1214/21-EJP593, Definition 3.1, equation (3.2), and the scaling hypotheses of Proposition 3.4, pp. 6–9.
