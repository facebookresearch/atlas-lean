# Semimartingale equation for the Simpson index

This page is about the Simpson index of a local community in the large-population limit of a Moran process with immigration and randomly varying selection. It asks which stochastic equation the index follows, and what each part of its drift means.

A local community of $J$ individuals of $S+1$ species evolves by a Moran process with immigration from a metacommunity with species proportions $p_t=(p_t^1,\dots,p_t^{S+1})$, where $p^i_t\ge0$ and $\sum_ip^i_t=1$. At each step one individual, chosen uniformly, dies. With probability $m^J_t$ it is replaced by an immigrant, which belongs to species $i$ with probability $p^i_t$. Otherwise it is replaced by the offspring of a parent from the community, which belongs to species $i$ with probability proportional to $X^i(1+s^{i,J}_t)$, where $X^i$ is the current proportion of species $i$. The immigration probability $m^J_t$ and the selective advantages $s^{i,J}_t$ form a random environment. Assume the following four conditions. First, the metacommunity proportions $p$ are constant. Second, $(m^J)$ and $(s^J)$ are independent Markov chains. Third, they are autonomous, which means that their evolution does not depend on the community. Fourth, their rescaled versions $Jm^J_{\lfloor tJ^2\rfloor}$ and $Js^J_{\lfloor tJ^2\rfloor}$, with $\lfloor tJ^2\rfloor$ the integer part of $tJ^2$, take values in finite sets and are bounded uniformly in $J$. Also, for distinct values $x\neq x'$, their rescaled transition probabilities $J^2P(x,x',J^{-2})$ converge to jump rates as $J\to\infty$, where $P(x,x',J^{-2})$ is the probability that the chain moves from $x$ to $x'$ in one step. So the limits $m_t$ and $s_t=(s^1_t,\dots,s^{S+1}_t)$ are Markov jump processes. Under weak selection and rare immigration, $Js^{i,J}_t\to s^i_t$ and $Jm^J_t\to m_t$. With time sped up by $J^2$, the species proportions $X_t=(X^1_t,\dots,X^{S+1}_t)$ converge in law to the solution of
$$ dX^i_t=\Big[m_t(p^i_t-X^i_t)+X^i_t\Big(s^i_t-\sum_k s^k_tX^k_t\Big)\Big]dt+\big(\sigma(X_t)\,dB_t\big)_i,\qquad (\sigma\sigma^{\top})_{ij}=2x^i(\delta_{ij}-x^j), $$
where $B$ is a standard Brownian motion, $\delta_{ij}$ is the Kronecker delta ($1$ if $i=j$ and $0$ otherwise), and $\sigma(x)$ is a matrix whose product with its transpose has the entries shown.

**Proposition.** The Simpson index $\mathscr S_t=\sum_{i=1}^{S+1}(X^i_t)^2$ (the probability that two randomly chosen individuals belong to the same species) satisfies
$$ d\mathscr S_t=\Big[2(1-\mathscr S_t)-2\sum_i s^i_tX^i_t(\mathscr S_t-X^i_t)+2m_t\Big(\sum_i p^i_tX^i_t-\mathscr S_t\Big)\Big]dt+dM_t $$
with $M$ a martingale: the three drift terms are neutral drift towards monodominance, a selection term, and an immigration term pulling towards the metacommunity overlap $\sum_ip^iX^i$.

## Expansion

Itô's formula for $(X^i)^2$ gives $2X^i\,dX^i+2X^i(1-X^i)\,dt$. Summing over species, the quadratic-variation terms add to $2(1-\mathscr S)$, the selection terms to $2\sum_is^i(X^i)^2-2\mathscr S\sum_ks^kX^k$, and the immigration terms to $2m(\sum_ip^iX^i-\mathscr S)$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 4 (Simpson index equation). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
