
# Two-location planning problem with two applications

Fix real numbers $v>0$, $g_1\ge 0$ and $g_2>0$ with $g_1+g_2\le 1$. The two-location planning data consist of three functions $\mu_2,\mu_1,\widetilde M:\mathbb R\to\mathbb R$. For every fraction $0<r<1$ of firms at location 2, the high queue is $\mu_2(r)=g_2/(vr)$. Put $p_2=(1-e^{-\mu_2(r)})/\mu_2(r)$. The low queue is $\mu_1(r)=(g_1+g_2-g_2p_2)/(v(1-r))$, and output is $\widetilde M(r)=(1-r)v(1-e^{-\mu_1(r)})+rv(1-e^{-\mu_2(r)})$. The definition imposes no conditions at other values of $r$.

For the auxiliary function $h$, see [Marginal Match](../marginal-match.md).

## Expansion

Statement prerequisites:

The definition uses [Two Location Planning Data](../two-location-planning-data.md) and [Offer Prob High](../offer-prob-high.md).

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- P. Kircher, "Efficiency of simultaneous search", *Journal of Political Economy* 117(5):861–913, 2009, <https://doi.org/10.1086/644791> (version read: the typeset journal article): equations (2)–(5) and the objective in (7), restricted here to interior splits.
