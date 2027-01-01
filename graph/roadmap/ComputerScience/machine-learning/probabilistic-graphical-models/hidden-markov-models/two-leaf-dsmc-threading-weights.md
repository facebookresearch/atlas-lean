# Two-leaf threading weights in the discretized coalescent

Consider the [discretized sequentially Markov coalescent](../../../../Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/genome-wide-genealogy-inference/discretized-sequentially-markov-coalescent-and-arg-threading.md)
(DSMC) with two labeled leaves, constant diploid population size $N>0$, recombination rate
$\rho\ge 0$ and sites $0,\ldots,T$ for $T\in\mathbb N$. Removing one leaf leaves a single branch at
each site and no retained recombinations. To attach it again, record the local root time at each
site and the cut, if any, at each boundary. The observed column $x_t$ contains both leaf symbols.

**Local trees and columns.** Use a positive integer $K$, the logarithmic grid $s_i=g(i)$,
$0\le i\le K$, and its midpoints $m_i=g(i+1/2)$ for $i < K$, where
$g(u)=((1+\delta s_K)^{u/K}-1)/\delta$ with $\delta,s_K>0$.
Write $d_i=s_{i+1}-s_i$ for $i < K$. The root-cut rule uses a width above the
root even when it is the oldest grid point; take that auxiliary width $d_K>0$ as an explicit
input. It adds no possible event time.

At site $t$ the attachment states are $(v_t,s_j)$, $0\le j\le K$, where $v_t$ is the sole
retained branch. Write $j$ for this local tree, with two branches of length $s_j$. The initial
weights, starting with two lineages at zero and forcing one by $s_K$, are

$$
p_0=0,\qquad p_j=e^{-s_{j-1}/(2N)}-e^{-s_j/(2N)}\quad(0<j<K),\qquad
p_K=e^{-s_{K-1}/(2N)}.
$$

Fix a root distribution $\nu$ on a finite alphabet and stochastic substitution matrices $M(s_j)$
for the two branches, with $M(0)$ the identity. For $x_t=(u,v)$ put
$E_t(j)=\sum_c\nu(c)M(s_j)_{cu}M(s_j)_{cv}$.

**One boundary.** A mark $r$ is either $\varnothing$ or $(w,k)$, naming one of the two leaf
branches $w$ and a grid index $0\le k\le K$. Write $H(j,r,b)$ for the weight of the mark and next root $b$
given root $j$. With $u_j=\exp(-2\rho s_j)$ and $C_j=2s_j+d_j$, set

$$
\begin{aligned}
H(j,\varnothing,b)&=u_j\mathbf 1_{b=j},\\
H(j,(w,k),b)&=\frac{1-u_j}{C_j}R_j(k)P_k(b),\\
R_j(k)&=\begin{cases}d_k&k<j,\\d_j/2&k=j,\\0&k>j.\end{cases}
\end{aligned}
$$

The second formula is **per branch**. After the cut there is one lineage to join. For $k<K$,
round the waiting time from $s_k$ using the midpoints and put the remaining tail at $s_K$:

$$
P_k(b)=\begin{cases}
0&b<k,\\
1-e^{-(m_k-s_k)/(2N)}&b=k,\\
e^{-(m_{b-1}-s_k)/(2N)}-e^{-(m_b-s_k)/(2N)}&k<b<K,\\
e^{-(m_{K-1}-s_k)/(2N)}&b=K.
\end{cases}
$$

For $k=K$, set $P_K(b)=\mathbf 1_{b=K}$. Thus both branch labels are included even for
unchanged root times; the null mark is a separate possibility.

**Full weight.** For root indices $z=(z_0,\ldots,z_T)$ and boundary marks
$r=(r_0,\ldots,r_{T-1})$ the complete weight, including the observed columns, is

$$
W(z,r)=p_{z_0}E_0(z_0)\prod_{t=0}^{T-1}\bigl[H(z_t,r_t,z_{t+1})E_{t+1}(z_{t+1})\bigr].
$$

For $T=0$ there is one empty mark sequence. When $L=\sum_{z,r} W(z,r)>0$, the posterior
on complete threadings is $\Pi(z,r)=W(z,r)/L$.

## Depends on

- [Discretized sequentially Markov coalescent and ARG threading](../../../../Biology/coalescent-theory/genomic-inference-of-genealogies-and-demography/genome-wide-genealogy-inference/discretized-sequentially-markov-coalescent-and-arg-threading.md)

## Proof depends on

None.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, pp. 4–7, equation (2) and Figure 3; pp. 17–19,
  equations (4)–(5), (10)–(16) and (18), specialized to two leaves. The extra root interval
  is described on p. 18; equation (4) does not prescribe a grid point beyond $s_K$.
  See also [Text S1](https://journals.plos.org/plosgenetics/article/file?type=supplementary&id=info:doi/10.1371/journal.pgen.1004342.s022),
  pp. 2–3, equations (S2)–(S6) for the two possible cut branches and the unchanged-tree case.
