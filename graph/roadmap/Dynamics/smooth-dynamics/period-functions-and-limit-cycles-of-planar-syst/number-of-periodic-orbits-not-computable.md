# The number of periodic orbits of planar polynomial vector fields is not computable

No algorithm computes, from a planar polynomial vector field, the number of periodic orbits of the differential equation it defines, already on the unit ball and also on the whole plane over a uniformly separated family of polynomials.

For $p\colon \mathbb{R}^2 \to \mathbb{R}^2$ with polynomial components consider the planar system

$$
x' = p(x) .
$$

Let $\Theta$ be the operator that maps $p$ to the number of periodic orbits of this system in a domain $A \subseteq \mathbb{R}^2$. Computability is in the sense of computable analysis: $p$ is given by a name, a sequence of rational approximations of its coefficients with prescribed precision, and $\Theta$ is computable if an oracle Turing machine outputs $\Theta(p)$ from any name of $p$.

**Theorem.** The operator $\Theta$, which maps a function $p\colon A \subseteq \mathbb{R}^2 \to \mathbb{R}^2$ with polynomial components to the number of periodic orbits of $x' = p(x)$, is not computable when (Theorem A of the source):

1. $A$ is the unit ball;
2. $A = \mathbb{R}^2$. In this case there exist a family of polynomials $\{p_n\}_{n \in \mathbb{N}}$ and $\delta > 0$ with $\|p_n - p_m\| \ge \delta$ for $n \ne m$ such that $\Theta$ is not computable even on the set $\{p_n : n \in \mathbb{N}\}$.

The second item shows that the non-computability is not a consequence of discontinuity of $\Theta$. Moreover, this family $\{p_n\}$ has no computable sharp upper bound on the number of its periodic orbits (Theorem C). By contrast, the number of periodic orbits is uniformly computable, with their positions to arbitrary precision, on the set of $C^1$ structurally stable vector fields on the closed unit disk (Theorem B).

## Depends on

None.

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A computable real parameter for diagonal halting](computable-diagonal-halting-parameter.md)
- [Periodic orbits of the radial cubic family](periodic-orbits-of-halting-cubics.md)
- [Orbit-count recurrence for the radial product family](orbit-count-for-halting-products.md)

## Expansion

The undecidability step uses the diagonal form of the halting problem: there is no algorithm deciding whether the machine of index $k$ halts on input $k$. Lemma 16 proves this by constructing a machine that halts precisely when a putative diagonal decider predicts nonhalting, then running that machine on its own index.

For the cubic family, specialize the radial cubic to $c=G(k)$ and construct coefficient names uniformly in $k$ from the rational approximations to $G(k)$. By the cubic orbit classification, the counts on the unit disk and on the whole plane both equal the indicator of $G(k)>0$. On either domain, composing a putative exact counter with the coefficient-name construction would therefore decide diagonal halting.

For the restricted whole-plane result, specialize the radial product fields $q_k$ to $a_i=G(i)$ for every positive integer $i$. Construct coefficient names for these fields uniformly in $k$ using the finite sums and products of the real parameters. A counter on this family would compute $N_k$ uniformly, and the recurrence would decide diagonal halting from $N_k-N_{k-1}$. The uniform separation assertion still requires specifying the polynomial norm and proving that there exists a single $\delta>0$ with $\|q_k-q_\ell\|\ge\delta$ for all distinct positive integers $k$ and $\ell$. The component degrees $2k+1$ distinguish the fields, but distinct degrees alone do not supply the norm estimate.

## Sources

- D. S. Graça and N. Zhong, "Computing the exact number of periodic orbits for planar flows", Transactions of the American Mathematical Society 375 (2022), no. 8, 5491–5538, https://doi.org/10.1090/tran/8644; read in arXiv:2101.07701v2 (Theorems A, B and C in the introduction, Section 2 on computable analysis, and Lemma 16 and the proof of Theorems A and C in Section 4 of arXiv:2101.07701v2).
