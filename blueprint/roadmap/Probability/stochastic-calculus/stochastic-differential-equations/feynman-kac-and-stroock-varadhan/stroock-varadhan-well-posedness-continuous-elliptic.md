# Stroock–Varadhan well-posedness for continuous uniformly elliptic diffusions

If $a : [0, \infty) \times \mathbb{R}^d \to \mathcal{S}_+^d$ is bounded, continuous, and uniformly positive definite and $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ is bounded and Borel measurable, then the Stroock–Varadhan martingale problem is well-posed and defines a strong Markov Feller diffusion.

Let $d \ge 1$, let $a : [0, \infty) \times \mathbb{R}^d \to \mathcal{S}_+^d$ be bounded and continuous such that there exists $\lambda > 0$ with $\langle \xi, a(t, x) \xi \rangle \ge \lambda \|\xi\|^2$ for all $(t, x) \in [0, \infty) \times \mathbb{R}^d$ and $\xi \in \mathbb{R}^d$, and let $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ be bounded and Borel measurable. Then for every initial condition $(s, x) \in [0, \infty) \times \mathbb{R}^d$, there exists a unique probability measure $\mathbb{P}_{s,x}$ on $C([0, \infty), \mathbb{R}^d)$ solving the Stroock–Varadhan martingale problem for $(b, a)$ starting at $(s, x)$. Moreover, $(s, x) \mapsto \mathbb{P}_{s,x}$ is weakly continuous and forms a strong Markov family.

## Depends on

- [Well-posed martingale problems give strong Markov families](../../../markov-chains/martingale-problems/well-posed-martingale-problems-yield-strong-mark.md)
- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Well-posed martingale problems give strong Markov families](../../../markov-chains/martingale-problems/well-posed-martingale-problems-yield-strong-mark.md)
- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Girsanov–Meyer theorem for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)

## Expansion

Decompose the proof into four self-contained stages following Stroock–Varadhan Chapters 6–7:
1. **Drift removal via Girsanov:** reduce general bounded measurable $b$ to $b \equiv 0$ using uniform ellipticity to bound $\sigma^{-1} b$ and applying the Girsanov–Meyer theorem.
2. **Small-oscillation perturbation:** establish uniqueness for $a(t, x)$ close in sup-norm to a constant symmetric positive-definite matrix $a_0$ via $L^p$ singular-integral (Calderón–Zygmund) estimates for the heat resolvent.
3. **Localization and pasting:** glue local martingale-problem solutions on open balls covering $\mathbb{R}^d$ via regular conditional probabilities at exit stopping times.
4. **Tightness and strong Markov property:** obtain existence by polygonal/mollified approximation with Kolmogorov–Chentsov tightness, and deduce the strong Markov property from uniqueness.

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Classics in Mathematics, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28999-2), Chapter 7, Theorem 7.2.1 and Chapter 6, Theorem 6.2.2.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.4, Theorem 5.4.28.
