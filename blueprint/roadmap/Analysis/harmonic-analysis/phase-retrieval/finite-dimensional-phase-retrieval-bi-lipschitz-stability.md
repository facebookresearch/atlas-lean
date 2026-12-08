# Bi-Lipschitz stability of injective finite-dimensional phase retrieval

In any finite-dimensional real or complex Hilbert space $\mathbb{K}^n$, injectivity of phase retrieval automatically implies global bi-Lipschitz stability in the quotient metric, providing the sharp finite-dimensional contrast to the universal instability of infinite-dimensional phase retrieval.

Let $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $n \ge 1$, and let $\Phi = (f_1, \dots, f_m)$ be a finite frame in $\mathbb{K}^n$ whose measurement map $\Phi x = (\langle x, f_j \rangle)_{j=1}^m \in \mathbb{K}^m$ does phase retrieval on $\mathbb{K}^n$ (for example, any real family satisfying the complement property, or any generic complex family with $m \ge 4n - 4$). Then there exist positive constants $0 < c \le C < \infty$ (depending on $\Phi$) such that for all $x, y \in \mathbb{K}^n$,

$$
c\,\inf_{\substack{\alpha \in \mathbb{K} \\ |\alpha| = 1}} \|x - \alpha y\|_2 \le \bigl\| |\Phi x| - |\Phi y| \bigr\|_2 \le C\,\inf_{\substack{\alpha \in \mathbb{K} \\ |\alpha| = 1}} \|x - \alpha y\|_2.
$$

Thus in finite dimensions, uniqueness and global Lipschitz stability are equivalent: restricting the signal space to a finite-dimensional frame satisfying the complement property (or complex injectivity) completely removes the infinite-dimensional instability exhibited by continuous Gabor phase retrieval.

The proof uses homogeneity to restrict to the compact set $\{(x, y) \in \mathbb{K}^n \times \mathbb{K}^n : \|x\|_2^2 + \|y\|_2^2 = 1\}$: if the lower Lipschitz ratio $\||\Phi x_k| - |\Phi y_k|\|_2 / d_\sim(x_k, y_k)$ tended to $0$, passing to a convergent subsequence $(x_k, y_k) \to (x, y)$ gives either $x \not\sim y$ with $|\Phi x| = |\Phi y|$ (contradicting injectivity) or $y = \alpha x$ with a nonzero tangent direction $h = \lim (x_k - \alpha_k y_k)/\|x_k - \alpha_k y_k\|$ satisfying $\operatorname{Re}(\langle x, f_j \rangle \overline{\langle h, f_j \rangle}) = 0$ for all $j$, which in turn produces distinct points $x + ih$ or $x \pm h$ with equal magnitudes, contradicting injectivity (Bandeira–Cahill–Mixon–Nelson; Cahill–Casazza–Daubechies).

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)
- [Finite frame](../../hilbert-spaces/frames-in-hilbert-spaces/is-frame.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)
- [Finite frame](../../hilbert-spaces/frames-in-hilbert-spaces/is-frame.md)
- [Frame operator](../../hilbert-spaces/frames-in-hilbert-spaces/frame-operator.md)

## Sources

- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, Theorem 2.1, [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
- A. S. Bandeira, J. Cahill, D. G. Mixon, and A. A. Nelson, *Saving phase: Injectivity and stability for phase retrieval*, Appl. Comput. Harmon. Anal. 37 (2014), 106–125, §3, [doi:10.1016/j.acha.2013.10.002](https://doi.org/10.1016/j.acha.2013.10.002).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, Theorem 3.1, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).
