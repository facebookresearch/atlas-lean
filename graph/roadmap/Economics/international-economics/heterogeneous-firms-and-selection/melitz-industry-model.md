# Industry equilibrium with heterogeneous firms (Melitz model)

Consider one monopolistically competitive sector in a closed economy. Its input price, spending and
CES price index are $w,X,P>0$, and its elasticity of substitution is $\sigma>1$. A firm takes
$A=XP^{\sigma-1}$ as given and faces demand $Ap^{-\sigma}$ at price $p>0$.

Entry costs $f_E>0$ input units. Productivity has probability law $G$ with Lebesgue density $g$,
zero on $(-\infty,0]$, and finite $(\sigma-1)$-moment. Producing $q$ at productivity $\varphi>0$
requires $f+q/\varphi$ input units, with $f>0$. Conditional on producing, price and quantity are
$p(\varphi)=\sigma w/((\sigma-1)\varphi)$ and $q(\varphi)=Ap(\varphi)^{-\sigma}$.
Write $r(\varphi)=p(\varphi)q(\varphi)$ for revenue and $\pi(\varphi)=B\varphi^{\sigma-1}-wf$
for the profit from producing, where $B=(\sigma-1)^{\sigma-1}w^{1-\sigma}A/\sigma^\sigma$.

Let $c>0$ be the candidate cutoff, $T=[c,\infty)$ and $M_E\ge0$ the entrant mass. With active
mass $M$, input supply $L$, aggregate revenue $R$ and aggregate profit $\Pi$, the equilibrium
predicate holds exactly when all the following conditions hold:

- For every $\varphi>0$, $\pi(\varphi)=r(\varphi)-w(f+q(\varphi)/\varphi)$ and
  $\varphi\ge c\iff\pi(\varphi)\ge0$; these are the productivities that produce.
- Zero profit at the cutoff and free entry require $Bc^{\sigma-1}=wf$ and $\int_T\pi\,dG=wf_E$.
- The price index and active mass satisfy $P^{1-\sigma}=M_E\int_T p^{1-\sigma}\,dG$
  and $M=M_E G(T)$.
- $R=M_E\int_T r\,dG$, $\Pi=M_E\int_T\pi\,dG$, $R=X$ and $L=(R-\Pi)/w+M_E f_E$.

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter): Section 3 (preferences (1)–(2), technology, firm behavior, entry and exit with the zero-profit condition (3) and free entry (4)) and Section 4.1 (the mass of active firms and factor-market clearing). The finiteness of $\int \varphi^{\sigma-1} dG$ is the condition under which the chapter's limit $J(\varphi^*) \to 0$ as $\varphi^* \to \infty$ holds.
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz (2003), whose published version was not read.
- M. J. Melitz, "The impact of trade on intra-industry reallocations and aggregate industry productivity", *Econometrica* 71(6):1695–1725, 2003, <https://doi.org/10.1111/1468-0262.00467> (the original model)
