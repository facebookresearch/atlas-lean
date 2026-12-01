# Kingman limit of genealogies of weighted resampling particle systems

Consider an interacting particle system with $N$ particles per generation in which each particle at time $t$ chooses a parent at time $t-1$; let $\nu_t^{(i)}$ be the number of offspring of particle $i$ and $a_t$ the vector of parental indices. Fix $n \le N$ particles at the final time and let $G_t^{(n,N)}$ be the partition of $[n]$ in which $i, j$ share a block iff they have a common ancestor $t$ generations back.

**Standing assumption (random assignment given all the offspring counts).** Conditionally on the offspring counts $(\boldsymbol\nu_r)_{r\ge1}$ of all the generations, the parental index vectors $a_1, a_2, \dots$ are independent, and each $a_t$ is uniform over all vectors with $\#\{j : a_t^{(j)} = i\} = \nu_t^{(i)}$ for every $i$.

With $(x)_k$ the falling factorial, define the pair-merger probability, the multiple-merger bound and the time change

$$c_N(t) = \frac{1}{(N)_2}\sum_{i=1}^N (\nu_t^{(i)})_2, \qquad D_N(t) = \frac{1}{N(N)_2}\sum_{i=1}^N (\nu_t^{(i)})_2\Big(\nu_t^{(i)} + \frac{1}{N}\sum_{j\ne i}(\nu_t^{(j)})^2\Big), \qquad \tau_N(t) = \min\Big\{s \ge 1 : \sum_{r=1}^s c_N(r) \ge t\Big\}.$$

**Theorem.** Under the standing assumption, suppose that for all $0 \le s < t < \infty$

$$\lim_{N\to\infty}\mathbb{E}\Big[\sum_{r=\tau_N(s)+1}^{\tau_N(t)} D_N(r)\Big] = 0, \qquad \lim_{N\to\infty}\mathbb{E}[c_N(t)] = 0, \qquad \lim_{N\to\infty}\mathbb{E}\Big[\sum_{r=\tau_N(s)+1}^{\tau_N(t)} c_N(r)^2\Big] = 0,$$

and $\mathbb{E}[\tau_N(t) - \tau_N(s)] \le C_{t,s}N$ for a constant independent of $N$. Then $(G^{(n,N)}_{\tau_N(t)})_{t\ge0}$ converges to Kingman's $n$-coalescent in the sense of finite-dimensional distributions as $N \to \infty$.

## Depends on

- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)

## Expansion

Under the standing assumption, the conditional transition probability from partition $\xi$ to $\eta$ at step $t$, given the offspring counts of all the generations, is a balls-in-boxes count, $p_{\xi\eta}(t) = (N)_{|\xi|}^{-1}\sum_{i_1,\dots,i_{|\eta|}\ \text{distinct}} \prod_k (\nu_t^{(i_k)})_{b_k}$, where $b_k$ blocks of $\xi$ merge into block $k$ of $\eta$. Elementary bounds show the probability of no merger is $1 - \binom{|\xi|}{2}c_N(t)$ up to $O(D_N)$ and $O(N^{-2})$ errors, a single binary merger has probability $c_N(t) + O(D_N)$, and anything else is $O(D_N)$. The time change accumulates pair-merger probability at unit rate, so summed over $[\tau_N(s), \tau_N(t)]$ the products of transition matrices converge to $e^{(t-s)Q}$ with $Q$ the Kingman rate matrix; the $c_N^2$ and $D_N$ conditions kill the error terms, and an optional-stopping argument handles the randomness of $\tau_N$.

The assumption conditions on the offspring counts of all the generations at once, because the finite-dimensional distributions are expectations of products of these conditional transition matrices. The per-generation form, with $a_t$ uniform given $\boldsymbol\nu_t$ alone, which exchangeable resampling schemes such as multinomial resampling satisfy, is weaker. The balls-in-boxes formula is valid when fitness is not hereditary, so that the offspring counts of distinct generations are independent, but random assignment does not hold for models with hereditary fitness. Sequential Monte Carlo is such a model: in a two-type sequential Monte Carlo model with multinomial resampling, the parent of a particle need not be uniformly distributed given the offspring counts of two consecutive generations.

## Sources

- Jere Koskela, Paul A. Jenkins, Adam M. Johansen and Dario Spanò, *Asymptotic genealogies of interacting particle systems with an application to sequential Monte Carlo*, Ann. Statist. 48(1) (2020), 560–583. <https://doi.org/10.1214/19-AOS1823> Section 2 (definitions of $c_N$, $D_N$, $\tau_N$; the standing assumption in its per-generation form, p. 5), Lemma 1, Theorem 1 (p. 8) and the first display of its proof (p. 9), which writes the finite-dimensional distributions as expectations of products of the transition matrices given the offspring counts. Erratum: Ann. Statist. 50(4) (2022), 2467–2468. <https://doi.org/10.1214/21-AOS2135> Locators and page numbers follow the preprint arXiv:1804.01811v7.
- Jere Koskela, Paul A. Jenkins, Adam M. Johansen and Dario Spanò, *Genealogical processes of sequential Monte Carlo methods and other non-neutral population models under rapid mutation*, arXiv:2406.16465v3. <https://arxiv.org/abs/2406.16465v3> Section 1: the transition formula (1) of the 2020 paper, which is incorrect in general; the random assignment condition behind it; its validity when fitness is not hereditary, so that the offspring counts of distinct generations are independent, and its failure when fitness is inherited; the conditioning on the offspring counts $\nu_1, \nu_2, \nu_3, \dots$ of all the generations that the argument of the 2020 paper requires; and the statement that random assignment does not hold for models with hereditary fitness.
- Sylvain Rubenthaler, *Counterexample to a transition probability formula for the ancestral process*, arXiv:2305.03560 (2023). <https://arxiv.org/abs/2305.03560> Section 2, pp. 3–4 (the per-generation assumption as Hypothesis 1, the transition formula (2.1) and the uniform choice of parent (2.2) behind it), Theorem 3.1, pp. 4–5, and Corollary 3.2, p. 8: in a two-type sequential Monte Carlo model with multinomial resampling and suitable parameters, the probability that the parent of a particle is particle 1, given that particle 1 has two offspring in each of two consecutive generations, is asymptotically larger than the uniform value $2/N$.
