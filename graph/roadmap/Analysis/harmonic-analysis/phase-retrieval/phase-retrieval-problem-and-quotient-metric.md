# Phase retrieval problem and quotient metric

The phase retrieval problem asks to recover a vector $f$ in a real or complex Hilbert space $\mathcal{H}$ up to an unavoidable global unimodular scalar factor from the pointwise magnitudes $|\mathcal{A} f|$ of a linear measurement operator $\mathcal{A}$, with stability measured in the phase-invariant quotient metric.

Let $\mathcal{H}$ be a Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $(\Omega, \mu)$ be a measure space (including a finite or countable counting-measure set $\Omega = I$ for frame measurements $(\mathcal{A} f)_i = \langle f, e_i \rangle$), and let $\mathcal{A} \colon \mathcal{H} \to L^2(\Omega, \mu)$ be a bounded linear operator. Define the global-phase equivalence relation $f \sim g$ on $\mathcal{H}$ by the existence of a scalar $\alpha \in \mathbb{K}$ with $|\alpha| = 1$ (so $\alpha \in \{\pm 1\}$ when $\mathbb{K} = \mathbb{R}$ and $\alpha = e^{i\theta} \in \mathbb{T}$ when $\mathbb{K} = \mathbb{C}$) such that $f = \alpha g$.

The **quotient metric** on $\mathcal{H} / \sim$ is

$$
d_{\sim}(f, g) = \inf_{\substack{\alpha \in \mathbb{K} \\ |\alpha| = 1}} \|f - \alpha g\|_{\mathcal{H}}.
$$

The measurement map $\mathcal{M}_{\mathcal{A}}(f) = |\mathcal{A} f| \in L^2(\Omega, \mu)$ **does phase retrieval** (is injective modulo global phase) if $|\mathcal{A} f| = |\mathcal{A} g|$ $\mu$-almost everywhere implies $f \sim g$. It does **stable (bi-Lipschitz) phase retrieval** with lower stability constant $c > 0$ (or Lipschitz inverse constant $C = 1/c$) if

$$
c\,d_{\sim}(f, g) \le \bigl\| |\mathcal{A} f| - |\mathcal{A} g| \bigr\|_{L^2(\Omega, \mu)} \qquad \text{for all } f, g \in \mathcal{H}.
$$

Since $\||\mathcal{A} f| - |\mathcal{A} g|\|_{L^2} \le \|\mathcal{A}\|\,d_{\sim}(f, g)$ holds automatically by the reverse triangle inequality, upper Lipschitz continuity is always satisfied for every bounded $\mathcal{A}$.

## Depends on

- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Proof depends on

- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Sources

- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356, §1–§2, [doi:10.1016/j.acha.2005.07.001](https://doi.org/10.1016/j.acha.2005.07.001).
- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, §1, [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, §2, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).
