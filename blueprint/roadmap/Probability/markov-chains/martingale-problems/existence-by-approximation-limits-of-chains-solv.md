# Limits of rescaled Markov chains solve the limit martingale problem

Let $E$ be a compact metric space, $T>0$, and $A$ a set of pairs $(f,Af)$ with $f,Af\in C(E)$. Let $\mathcal G\subseteq A$ be a countable set such that every pair of $A$ is the bounded-pointwise limit of a sequence in $\mathcal G$, as in [the countable core lemma](countable-bounded-pointwise-graph-core-for-marti.md). For each $N$ let $(Y^N_k)_{k\ge0}$ be a Markov chain on $E_N\subseteq E$ with transition operator $P_N$, let $M_N\to\infty$, and put

$$X^N_t=Y^N_{\lfloor tM_N\rfloor},\qquad A_Nf=M_N\,(P_Nf-f)\ \text{ on }E_N .$$

Assume

1. $\sup_{x\in E_N}|A_Nf(x)-Af(x)|\to0$ for every $(f,Af)\in\mathcal G$;
2. $X^N_0\Rightarrow\mu$;
3. the laws of $X^N$ are C-tight in $D([0,T],E)$.

Then every subsequential limit in law $X$ of $(X^N)$ has continuous paths and solves the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) on $[0,T]$ with respect to its natural filtration. Uniqueness for the limit problem is a separate hypothesis; with it, the [diffusion-approximation theorem](diffusion-approximation-framework-process-level.md) gives convergence of the whole sequence.

## Depends on

- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)
- [Martingale problems](martingale-problems-generic-definition.md)
- [C-tightness: tight laws with vanishing maximal jumps have continuous limit points](../../convergence-of-measures/skorokhod-space/c-tightness-criterion.md)

## Proof depends on

- [Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence](diffusion-approximation-framework-process-level.md)
- [Dynkin martingale of a discrete-time Markov chain](../markov-and-strong-markov-properties/martingale-dynkin.md)
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)

## Expansion

**The identity on the grid.** Fix $(f,Af)\in\mathcal G$, times $0\le t_1<\cdots<t_r\le s\le t\le T$,
and a cylinder test $H(z)=\prod_i\phi_i(z(t_i))$, with the $\phi_i$ bounded continuous and real.
Set $m=\lfloor M_Ns\rfloor$ and $\ell=\lfloor M_Nt\rfloor$. The test $H(X^N)$ is measurable
at chain step $m$, since $\lfloor M_Nt_i\rfloor\le m$. By the
[discrete Dynkin martingale](../markov-and-strong-markov-properties/martingale-dynkin.md),

$$\mathbb E\left[\left(f(Y^N_\ell)-f(Y^N_m)-\frac{1}{M_N}\sum_{k=m}^{\ell-1}A_Nf(Y^N_k)\right)H(X^N)\right]=0.$$

The sum with its factor $1/M_N$ is exactly the integral of $A_N f(X^N_u)$ over
$[m/M_N,\ell/M_N]$, because the step path is constant on each grid cell. Replacing those
endpoints by $s,t$ changes the integral by at most $2\sup_{E_N}|A_N f|/M_N$, before multiplying
by $\lVert H\rVert_\infty$. This also covers $m=\ell$, when the sum is empty, and intervals with
a partial final cell. The evaluations of $f$ already agree at the grid and requested times.

**A test on the common path space.** By uniform consistency, $\sup_{E_N}|A_N f|$ stays bounded
for large $N$, and replacing the integral of $A_N f$ on $[s,t]$ by that of $Af$ costs at most
$(t-s)\sup_{E_N}|A_N f-Af|$. Thus the expectation of

$$z\longmapsto\left(f(z(t))-f(z(s))-\int_s^t Af(z(u))\,du\right)H(z)$$

on $X^N$ tends to zero, with the sum of the two error bounds multiplied by $\lVert H\rVert_\infty$.
The replacement is made first because $A_N f$ is defined only on $E_N$. The displayed
functional is bounded and Borel on $D([0,T],E)$: coordinate evaluations are Borel, and the
integral is the limit of Riemann sums for the bounded càdlàg real function $Af\circ z$.

**Pass to each subsequential limit.** Along any subsequence converging weakly in J1,
C-tightness puts its limit law on continuous paths. J1 alignment at a continuous path implies
uniform convergence, by uniform continuity of that path and the vanishing time displacement.
The evaluations, the cylinder test and the integral of continuous bounded $Af$ are therefore
continuous at every such path. The almost-sure continuity form of the Portmanteau theorem
passes the expectations of this bounded Borel test to the limit. Evaluation at zero is continuous because
all time changes fix zero. Using $X^N_0\Rightarrow\mu$ gives the initial law $\mu$.

**Recover all martingale tests.** For fixed $s,t$ and core pair, the real span of the products
of bounded continuous coordinate tests at times at most $s$, including the constant test, is
an algebra generating the natural past sigma-field, since continuous functions generate the
Borel sets of the compact metric state space. Linearity and the functional monotone class theorem
extend the identities to all bounded natural-past tests. The
[bounded-pointwise core lemma](countable-bounded-pointwise-graph-core-for-marti.md) then extends
the martingale identity to every pair of $A$. This identifies the limit without asserting uniqueness.

- Application to Wright–Fisher chains with selection, which constructs a solution of the selection Wright–Fisher martingale problem (compare the [existence of the selection-mutation Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/existence-of-the-selection-mutation-wf-diffusion.md)).

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (background on martingale problems and approximation).
