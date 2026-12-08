# Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence

Let $E$ be a compact metric space and $T>0$. For each $N$ let $(Y^N_k)_{k\ge0}$ be an $E_N$-valued Markov chain, $E_N\subseteq E$, and define the rescaled process

$$X^N_t=Y^N_{\lfloor tM_N\rfloor},\qquad 0\le t\le T,$$

with a time scale $M_N\to\infty$ (generations per unit of time; any state scaling is built into the embedding $E_N\subseteq E$). Let $A$ be an operator with $\mathcal D(A)\subseteq C(E)$ and $\mu$ a probability measure on $E$. Assume:

1. the laws of $X^N$ in the [Skorokhod space](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D([0,T],E)$ are tight, and $X^N_0\Rightarrow\mu$;
2. every subsequential limit in law of $(X^N)$ solves the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) on $[0,T]$;
3. the $(A,\mu)$ martingale problem has at most one solution in $D([0,T],E)$ (in law), for instance by [duality](uniqueness-of-martingale-problems-by-duality.md).

Then $X^N\Rightarrow X$ in $D([0,T],E)$, where $X$ is the unique solution. If the laws of $X^N$ are C-tight, $X$ has continuous paths.

## Proof

Write $D=D([0,T],E)$ with its $J_1$ topology and $Q_N=\mathcal L(X^N)$. A compact metric space is Polish, hence so is $D$. Prokhorov's theorem for probability measures on a complete separable metric space (Ethier–Kurtz, Chapter 3, Theorem 2.2) therefore gives relative compactness of $(Q_N)$ in the weak topology. In particular, every subsequence has a further weakly convergent subsequence. Evaluation at time zero is continuous in $J_1$, since all the time changes fix zero; the initial law of any such limit is $\mu$.

Take one of these subsequential limits $Q$. By assumption 2 the coordinate process under $Q$ solves the stated martingale problem. This gives existence, whereas assumption 3 alone gives only at most one solution. By the same assumptions every subsequential weak limit must be the **same path law** $Q$. If the sequence did not converge to $Q$, some open weak neighborhood of $Q$ would be missed by an entire subsequence. The complement of that neighborhood is closed, so a convergent further subsequence from it could not have limit $Q$, a contradiction. Thus $Q_N\Rightarrow Q$.

The uniqueness assumption is about laws on $D$. If it is first formulated as equality of finite-dimensional distributions, the [coordinate characterization of the Borel $\sigma$-algebra](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md) identifies the path laws. No separate assumption of finite-dimensional convergence is needed.

If the sequence is C-tight, every subsequential weak limit is concentrated on continuous paths, in particular $Q$. Neither the tightness alone nor the argument identifying all limits with one law implies continuity without this extra hypothesis.

## Wright–Fisher normalization

For the neutral haploid Wright–Fisher chain with $M$ gene copies, take one unit of rescaled time to be $M$ generations. Given the allele frequency $x\in\{0,1/M,\ldots,1\}$, its next value is $U/M$ with $U\sim\mathrm{Bin}(M,x)$. Put $\Delta=U/M-x$ and let $P_M$ be the one-step transition operator. Then $\mathbb E_x\Delta=0$ and $M\mathbb E_x\Delta^2=x(1-x)$. The fourth moment satisfies $\sup_x \mathbb E_x\Delta^4=O(M^{-2})$: in the fourth power of the sum of $M$ independent centered Bernoulli variables, only the individual fourth powers and the products of pairs of squares can contribute in expectation. The factors are bounded by one, and there are $O(M^2)$ such terms before division by $M^4$.

For $f\in C^2([0,1])$, Taylor's formula gives

$$f(x+\Delta)-f(x)=f'(x)\Delta+\tfrac12 f''(x)\Delta^2+R(x,\Delta),\qquad |R(x,\Delta)|\le\tfrac12\Delta^2\omega_{f''}(|\Delta|),$$

where $\omega_{f''}$ is the modulus of continuity of $f''$. On $|\Delta|\le\varepsilon$, the expectation of $M|R|$ is at most $\omega_{f''}(\varepsilon)/8$. On $|\Delta|>\varepsilon$ it is at most $\lVert f''\rVert_\infty M\mathbb E_x\Delta^4/\varepsilon^2$, which tends to zero uniformly in $x$ for fixed $\varepsilon>0$. Letting $\varepsilon$ decrease to zero then shows that $M(P_Mf-f)$ converges uniformly on the frequency grids to $Af(x)=\tfrac12x(1-x)f''(x)$. This is the generator computation; it does not by itself supply tightness, identification of path-space limits, or uniqueness.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [D([0,T],E) is Polish for Polish E](../../convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 3, Theorem 2.2 (Prokhorov on complete separable metric spaces); Chapter 4, Theorem 8.10 (a related compactness and martingale-problem uniqueness argument on the infinite horizon); Chapter 10, §1, equations (1.12), (1.20), and (1.22)–(1.27) (Wright–Fisher sampling, the time convention and uniform generator approximation, with $M=2N$ gene copies in their notation). The binomial update above is the neutral, no-mutation specialization to two alleles.
