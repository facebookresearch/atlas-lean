# Heuristic square-root running time of Pollard rho for discrete logarithms

Let $(r_k)_{k\ge1}$ be a sequence of primes with $r_k\to\infty$. For each $k$, let $G_k$ be a group, let $g_k\in G_k$ have order $r_k$, let $h_k\in\langle g_k\rangle$, sample a Pollard-rho step map according to Galbraith's random-walk model, and choose a nonempty set of distinguished points $D_k\subseteq\langle g_k\rangle$ with density $\theta_k=|D_k|/r_k$. Start walks at $g_k^{a_0}h_k^{b_0}$ with $a_0,b_0$ independently and uniformly distributed modulo $r_k$, run each walk until it reaches $D_k$, and store the endpoint and its coefficients. Stop when two walks reach the same distinguished point. Expectations and probabilities are taken over the random choices of the step-map parameters and starting coefficients.

Galbraith's random-walk model makes the following heuristic assumptions along this family:

1. cycles and wasted walks contribute negligibly, and if $N_k$ is the number of calls to the walk function before the first collision, then $\mathbb{E}[N_k]=(\sqrt{\pi/2}+o(1))\sqrt{r_k}$;

2. after the first collision, the expected number of additional calls before both paths reach their common distinguished point is $2/\theta_k$;
3. at the detected collision, the two $h_k$-coefficients are independent and uniformly distributed modulo $r_k$.

If $\theta_k>\log(r_k)/\sqrt{r_k}$ for all sufficiently large $k$, the model predicts

$$
\mathbb{E}[\text{walk-function calls}]
=\mathbb{E}[N_k]+\frac{2}{\theta_k}
=\left(\sqrt{\frac\pi2}+o(1)\right)\sqrt{r_k}.
$$

The collision-recovery step fails with probability $1/r_k=o(1)$.

Galbraith counts one group operation for each call to the walk function. The cost does not separately include the exponentiations that form fresh starting points or the precomputation of the multipliers $g_j$, and it is not a bit-complexity bound.

## Expansion

A good expansion replaces Heuristic 14.2.15 with a settled probabilistic model and theorem. It should define the probability space for the walk or selection function, distinguish sampled starting elements from calls to the walk function, prove the first-collision asymptotic and the distinguished-point detection delay, and state exactly which implementable or idealized rho walk the result covers. Galbraith §14.2.5 says that no complete rigorous analysis is known for the implementable walk and that existing results use an idealized random selection function.

## Depends on

- [Pollard rho walks for discrete logarithms](pollard-rho-discrete-logarithm-walk.md)
- [Recovering a discrete logarithm from a Pollard-rho collision](pollard-rho-discrete-logarithm-collision-recovery.md)

## Proof depends on

None.

## Informally uses

- [The exact collision probability](../../../hash-functions/birthday-bound/collision-prob-eq.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 Chapter 14, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, read December 12, 2026, Definition 14.2.11, Lemma 14.2.14, Heuristic 14.2.15 and Theorem 14.2.16 with its proof, printed pp. 293–295; limitations and idealized random-selection-function results in §14.2.5, printed pp. 296–297.
