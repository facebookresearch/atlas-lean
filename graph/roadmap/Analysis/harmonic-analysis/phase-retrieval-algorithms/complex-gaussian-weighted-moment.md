# Intensity-weighted moment of a complex Gaussian vector

Let $n$ be a positive integer, let $x\in\mathbb C^n$ be a deterministic unit vector in the Euclidean norm, and let $g$ be one vector from the complex Gaussian sampling model. Set $a=\sqrt{2}\,g$, so each real and imaginary coordinate of $a$ has variance one. Writing $^*$ for conjugate transpose and $I_n$ for the identity matrix, the entrywise expectation is

$$
\mathbb E\bigl[|a^*x|^2 aa^*\bigr]=4I_n+4xx^*.
$$

## Depends on

- [Gaussian sampling model for phase retrieval](gaussian-phase-retrieval-sampling.md)

## Proof depends on

None.

## Sources

- P. Netrapalli, P. Jain, and S. Sanghavi, "Phase Retrieval Using Alternating Minimization", IEEE Transactions on Signal Processing 63 (2015), 4814–4826, doi:10.1109/TSP.2015.2448516, arXiv:1306.0160v2, §2 and Appendix A.1, opening population-moment calculation in the proof of Theorem 4.1.
