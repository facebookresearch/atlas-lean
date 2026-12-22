# Topological pressure

[Topological entropy](../topological-entropy/README.md) counts distinguishable orbit segments. Pressure lets one segment count more than another. For a continuous self-map $T$ of a nonempty compact metric space $(X,d)$ and a continuous real potential $\varphi$, the weight of the segment starting at $x$ is $\exp(S_n\varphi(x))$, where $S_n\varphi(x)=\sum_{j=0}^{n-1}\varphi(T^jx)$. All logarithms are natural. Adding a constant $c$ to the potential multiplies every weight by $e^{nc}$: it adds $c$ to the pressure without changing the map or its entropy.

## Comparing weighted samples

Write $d_n(x,y)=\max_{0\le j<n}d(T^jx,T^jy)$. Let $Z_n(\varepsilon)$ be the supremum of the weight sums over $d_n$-separated sets (distinct points at distance **at least** $\varepsilon$), and $Q_n(\varepsilon)$ the infimum over finite sets whose **closed** $d_n$-balls of radius $\varepsilon$ cover $X$. A maximal separated set spans. Conversely, assign each point of a $3\varepsilon$-separated set to a spanning centre within $\varepsilon$. Two assigned to the same centre would be at distance at most $2\varepsilon$. This injection need not preserve weights: at each of the $n$ visits the potential can change by at most $\omega(\varepsilon)=\sup_{d(u,v)\le\varepsilon}|\varphi(u)-\varphi(v)|$. Thus

$$
e^{-n\omega(\varepsilon)} Z_n(3\varepsilon)\le Q_n(\varepsilon)\le Z_n(\varepsilon).
$$

Take $n^{-1}\log$, then the upper limit as $n\to\infty$ **at fixed radius**, then the limit as $\varepsilon\downarrow0$. The two rates agree since $\omega(\varepsilon)\to0$; their common value is $P(T,\varphi)$. Zero potential gives entropy. The weights lie between $e^{n\min\varphi}$ and $e^{n\max\varphi}$, so $h_{\rm top}(T)+\min\varphi\le P(T,\varphi)\le h_{\rm top}(T)+\max\varphi$. Replacing $\varphi$ by $\varphi+u\circ T-u$ for continuous $u$ leaves the pressure unchanged: the additional orbit sum is $u(T^nx)-u(x)$, uniformly bounded in $n$, and the integral of the added term is zero for every invariant probability.

## Why a partition sum gives free energy

Let $M_T(X)$ be the invariant Borel probability measures and $h_\mu(T)$ the [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md). The variational principle is

$$
P(T,\varphi)=\sup_{\mu\in M_T(X)}\left(h_\mu(T)+\int_X\varphi\,d\mu\right).
$$

An attaining law is called an *equilibrium state*. There need not be one. Benoist and Paulin pose the problem for a homeomorphism; the formula also holds for continuous maps, without invertibility or finite entropy. The finite calculation behind both inequalities is the [Gibbs inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md): for probabilities $p_i$ and real $a_i$, the difference between $\log\sum_i e^{a_i}$ and $H(p)+\sum_i p_i a_i$ is the relative entropy of $p$ with respect to $g_i=e^{a_i}/\sum_j e^{a_j}$. It vanishes precisely when $p=g$. Here $H(p)=-\sum_i p_i\log p_i$, with $0\log0=0$.

**From samples to an invariant law.** At fixed $\varepsilon$, take separated sets $E_n$ of weight $W_n\ge Z_n(\varepsilon)/2$. First choose lengths realising the upper growth rate. On each sample put the Gibbs weights $e^{S_n\varphi(x)}/W_n$ to get $\nu_n$. Along those lengths take a further subsequence on which $\mu_n=n^{-1}\sum_{j<n}(T^j)_*\nu_n$ converges weakly to $\mu$. The difference $T_*\mu_n-\mu_n=((T^n)_*\nu_n-\nu_n)/n$ tends weakly to zero, so $\mu$ is invariant. Now take a finite partition $\alpha$ of diameter less than $\varepsilon$ with $\mu$-null boundaries (use balls of null-boundary radii and take successive differences). Each atom of $\alpha^n=\bigvee_{j<n}T^{-j}\alpha$ contains at most one sample point. Gibbs equality gives $\log W_n=H_{\nu_n}(\alpha^n)+n\int\varphi\,d\mu_n$.

For fixed $q<n$, split a name into blocks of $q$ at each of the $q$ starting offsets. The two uncovered ends cost at most $2q\log|\alpha|$ per offset. Sum, use subadditivity for each split and concavity over the translated laws. This gives

$$
\frac1n\log W_n\le \frac1q H_{\mu_n}(\alpha^q)+\int\varphi\,d\mu_n+\frac{2q}{n}\log|\alpha|.
$$

First pass to the chosen weak limit: invariance makes the boundaries of $\alpha^q$ null too. Then let $q\to\infty$. The fixed-radius rate is at most $h_\mu(T,\alpha)+\int\varphi\,d\mu$. Take the supremum over laws before shrinking the radius: the law constructed at one radius need not work at another.

**From a law to samples.** Fix an invariant $\mu$ and a finite measurable partition $\alpha$. Take disjoint compact cores inside its atoms; call the partition into the nonempty cores and the remainder $\beta$. By regularity the remainder can have mass so small that $H_\mu(\alpha\mid\beta)\le1$ (only on the remainder is the $\alpha$-name unknown). Choose $\varepsilon$ with distinct cores more than $2\varepsilon$ apart and $\omega(\varepsilon)\le1$. For each nonempty $\beta^n$-atom choose a point of its closure maximising $S_n\varphi$ there, and assign it to an $\varepsilon$-spanning centre. For one centre and each time there are only two possibilities: the remainder or the single core its ball can meet. Thus at most $2^n$ atoms are assigned there. The log-sum inequality on the atoms, with their masses and the chosen maxima, gives

$$
H_\mu(\beta^n)+n\int\varphi\,d\mu\le\log Q_n(\varepsilon)+n\bigl(\log 2+\omega(\varepsilon)\bigr).
$$

Divide by $n$ and take rates. Since $h_\mu(T,\alpha)\le h_\mu(T,\beta)+H_\mu(\alpha\mid\beta)$, the supremum over $\alpha$ bounds free energy by $P(T,\varphi)+2+\log 2$. Apply this estimate to $T^k,S_k\varphi$. The [entropy power rule](../../ergodic-theory/entropy-of-factors-and-processes/powers-products-and-mixtures.md) and invariance multiply free energy by $k$. A set separated at $n$ block times is separated at $kn$ ordinary times, with identical weights, so $P(T^k,S_k\varphi)\le kP(T,\varphi)$. Divide by $k$ and let $k\to\infty$ to remove the error.

In fact pressure also scales by exactly $k$. For the reverse inequality choose $\delta>0$ so that $d(u,v)<\delta$ implies $d(T^iu,T^iv)<\varepsilon$ for all $0\le i<k$. Separation at any of the first $m$ ordinary times forces $\delta$-separation at one of the first $n=\lceil m/k\rceil$ block times. Padding to $kn$ changes the orbit sum by at most $(k-1)\|\varphi\|_\infty$. Taking rates gives the reverse inequality without assuming that the original upper limit was realised on multiples of $k$.

## Sampling periodic paths

On the bilateral path shift of a primitive zero-one matrix $A$ on a nonempty finite alphabet, give an allowed edge $i\to j$ potential $\varphi_{ij}$. Put $B_{ij}=e^{\varphi_{ij}}$ there and zero elsewhere. Products along $n$ edges sum to $(B^n)_{ij}$ for paths from $i$ to $j$. For $\lambda=\rho(B)$ take the [positive Perron vectors](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md) with $Br=\lambda r$, $l^tB=\lambda l^t$, $l^tr=1$.

**Pressure from words at a fixed radius.** Write $\Lambda$ for the alphabet and use the bilateral metric $d(x,y)=\sup_{j:x_j\ne y_j}2^{-|j|}$, with $d(x,x)=0$. The total weight of the admissible words on $[0,n]$ is $U_n=\sum_{i,j}(B^n)_{ij}$: each word specifies exactly the $n$ edges contributing to $S_n\varphi$. Extend each word to one bilateral path (primitivity supplies incoming and outgoing edges at every vertex). Two different words disagree either at a symbol seen at the origin before time $n$, or at their last symbol, seen at coordinate $1$ at time $n-1$. Thus the representatives are separated by **at least** $1/2$ in $d_n$.

Conversely, fix $0<\varepsilon\le1/2$ and choose $L\ge1$ with $2^{-(L+1)}<\varepsilon$. Agreement on $[-L,n-1+L]$ gives agreement on $[-L,L]$ at each of the $n$ observation times, hence $d_n<\varepsilon$. A separated set has at most one point per padded word. Each word on $[0,n]$ has at most $|\Lambda|^{2L-1}$ paddings ($L$ symbols on the left, $L-1$ on the right), all with the same weight. It follows that

$$
U_n\le Z_n(1/2)\le Z_n(\varepsilon)\le |\Lambda|^{2L-1}U_n.
$$

The Perron limit gives $\lambda^{-n}U_n\to(\sum_i r_i)(\sum_j l_j)>0$. At each such fixed radius the padding factor is independent of $n$, so $n^{-1}\log Z_n(\varepsilon)\to\log\lambda$. Shrinking the radius now gives $P(\sigma,\varphi)=\log\lambda$ without using the variational principle.

In the forward-time convention the stochastic matrix is $K_{ij}=B_{ij}r_j/(\lambda r_i)$ and its stationary law is $s_i=l_i r_i$. The eigenvector equations give both identities. For an allowed cylinder $C=[i_0\ldots i_k]$ put $b(C)=\prod_{a=0}^{k-1}B_{i_a i_{a+1}}$. Multiplying transitions gives its stationary Markov mass $l_{i_0}r_{i_k}\lambda^{-k}b(C)$: the only correction to the exponential weight is a bounded positive endpoint factor and the normalisation per edge.

Why does this maximise over **all** invariant laws? For any stationary path law $\eta$, condition the next symbol on each positive-mass history of length $m\ge1$ ending at $i$. Its conditional entropy is at most its cross-entropy against $K_{i\cdot}$, with equality only for that row. Averaged over histories the cross-entropy is $\log\lambda-\int\varphi\,d\eta$: the $\log r$ terms cancel by stationarity. The conditional entropies decrease to $h_\eta$ by the chain rule and the coordinate generator. The Markov law uses the prescribed rows after every history, so its free energy is $\log\lambda=P(\sigma,\varphi)$. If any law attains this value, every finite-history bound is equality, forcing the same rows after every positive-mass history. Its one-site law must be $s$ by irreducibility; this fixes all cylinders. At zero potential this is the [Parry law](../../ergodic-theory/entropy-of-factors-and-processes/entropy-maximising-transition-laws.md); the [triplet-potential model](../../../Biology/bioinformatics/motifs-and-regulatory-genomics/topological-pressure-of-dna-sequences/equilibrium-measure-of-a-triplet-potential-on-dna-sequences.md) uses overlapping symbol pairs as states.

Sample each *point fixed by* $\sigma^N$ with weight $e^{S_N\varphi}$, normalised by $\operatorname{tr}(B^N)$, positive for all sufficiently large $N$. These are marked points of period **dividing** $N$, not one sample per primitive orbit. For $N>k$ the cylinder's remaining $N-k$ edges must return to its first symbol. Hence its sample probability is

$$
\frac{b(C)(B^{N-k})_{i_k i_0}}{\operatorname{tr}(B^N)}\ \longrightarrow\ b(C)\lambda^{-k}r_{i_k}l_{i_0}.
$$

Indeed $\lambda^{-N}B^N\to rl^t$ and $\operatorname{tr}(rl^t)=1$. These point samples are shift-invariant (cyclic rotation preserves the total weight). The limit therefore holds on cylinders at every starting coordinate; locally constant functions are uniformly dense, giving weak convergence to the equilibrium law. Irreducibility alone does not suffice for this all-length sampling assertion: a periodic graph can have zero trace at infinitely many lengths.

## Sources

- Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires*, [January 2003 exam E.11.64 I–III, pp. 117–120](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=117) and [worked indications, pp. 123–129](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=123). The scale comparison keeps the variation of the potential; the Markov formulas here use forward rows rather than backward columns.
- Y.-L. Cao, D.-J. Feng and W. Huang, [*The thermodynamic formalism for sub-additive potentials*](https://www.math.cuhk.edu.hk/~djfeng/fengpapers/thermo-submultiplicative/Cao1415_9.pdf), *Discrete and Continuous Dynamical Systems* **20** (2008), 639–657, eq. (1) and Theorem 1.1. Their separated-set theorem specialises to Walters's continuous-map principle by taking $f_n=\exp(S_n\varphi)$, for which $n^{-1}\int\log f_n\,d\mu=\int\varphi\,d\mu$.
- J. Bricmont, [*On the transport of equilibrium states*](https://www.numdam.org/article/AIHPA_1978__28_4_423_0.pdf), *Annales de l’I.H.P., Section A* **28** (1978), 423–429, §1, especially p. 424: separated and spanning samples, invariant probabilities and the ordinary pressure principle, before the additional hypotheses for transporting states through a factor.
- Tau Ceti contributors, [variational principle for map pressure](https://github.com/TauCetiProject/TauCeti/blob/6369daa1b8fea0b74f29e0a0452db56a77418f75/TauCeti/Dynamics/Ergodic/MeasureEntropy/Pressure/Variational.lean#L80-L97), external formal proof for continuous maps of compact metric spaces.
