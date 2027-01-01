# Dixit-Stiglitz constrained optimality of CES variety

Dixit and Stiglitz show that with constant-elasticity preferences over varieties, Chamberlinian monopolistic competition with free entry delivers exactly the variety and firm scale a planner would choose if every firm had to break even.

**Setting.** A consumer with income $I>0$ consumes a numeraire $x_0$ and varieties $x_1,\dots,x_n$ through $u(x_0,V)$ with

$$
V=\Big(\sum_{i=1}^{n}x_i^{\rho}\Big)^{1/\rho},\qquad 0<\rho<1,\qquad \sigma=\frac{1}{1-\rho}>1 .
$$

Each variety costs a fixed $a>0$ plus marginal cost $c>0$ in numeraire. In a symmetric configuration with $n$ varieties at price $p$, the price index of $V$ is $P_V=p\,n^{-1/(\sigma-1)}$, and the consumer spends $E(P_V)\in(0,I)$ on the group. Assume $u$ is strictly increasing in $x_0$ and the consumer buys a cost-minimizing basket of varieties with the amount $E(P_V)$ spent on them. Assume $E$ is continuous and nondecreasing in $P_V$, as with a Cobb-Douglas $u$, where $E$ is constant. Use an atomless mass $n>0$ of differentiated varieties, interpreting the CES sum as an integral, with each individual firm treating the sectoral price index and group expenditure as fixed when setting its price.

**Theorem (Dixit and Stiglitz 1977).** The symmetric free-entry equilibrium is unique and has

$$
p=\frac{\sigma}{\sigma-1}\,c,\qquad x=\frac{(\sigma-1)a}{c},\qquad n=\frac{E(P_V)}{\sigma a}.
$$

The constrained optimum, which maximizes utility over $n>0$ and a common price $p$ subject to each firm breaking even, $px=a+cx$, with consumers choosing demands at price $p$, has the same $p$, $x$ and $n$.

## Expansion

- Each firm faces demand elasticity $\sigma$ when $n$ is large, so profit maximization gives the markup $\sigma/(\sigma-1)$; zero profit then fixes $x$, and $npx=E$ fixes $n$.
- Under break-even, $x=a/(p-c)$ and $n=E(P_V)(p-c)/(ap)$, so the attainable price index is $P_V=p^{1/\rho}(p-c)^{-(1-\rho)/\rho}\,(E/a)^{-(1-\rho)/\rho}$.
- For fixed $E$ this is minimized exactly at $p=c/\rho$, the equilibrium markup, whatever $E$ is.
- Monotonicity of $E$ makes the self-consistent price index unique, and it is lowest at $p=c/\rho$. Utility decreases strictly in $P_V$: at a lower index the same $V$ costs less, and the income saved buys more of $x_0$. So the constrained optimum coincides with the equilibrium. If $u$ were not strictly increasing in $x_0$, different indices could give the same utility and the constrained optimum need not be unique.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dixit and Stiglitz (1977), Monopolistic Competition and Optimum Product Diversity, American Economic Review 67(3).
- [Dixit and Stiglitz, Monopolistic competition and optimum product diversity (February 1975 version), reprinted in The Monopolistic Competition Revolution in Retrospect (2001)](https://doi.org/10.1017/cbo9780511492273.005)
