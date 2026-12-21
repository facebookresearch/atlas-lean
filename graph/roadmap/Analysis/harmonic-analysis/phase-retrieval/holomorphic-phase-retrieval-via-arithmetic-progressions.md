# Holomorphic phase retrieval via arithmetic progressions

A union of parallel lines $e^{i\theta}(\mathbb{R} + i\Lambda)$ in $\mathbb{C}$ is a phase-retrieval uniqueness set for any space of entire functions containing all exponential functions (in particular $\mathcal{F}^2(\mathbb{C})$) if and only if the offset set $\Lambda \subseteq \mathbb{R}$ is not contained in any arithmetic progression $a\mathbb{Z} + b$.

Let $\theta \in \mathbb{R}$, let $\Lambda \subseteq \mathbb{R}$ be any nonempty subset, and let $\mathcal{F}$ be a vector space of entire functions on $\mathbb{C}$ that contains every exponential function $z \mapsto e^{\xi z}$ for $\xi \in \mathbb{C} \setminus \{0\}$ (for example, the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$). Define the union of parallel lines

$$
L_\theta(\Lambda) = e^{i\theta}(\mathbb{R} + i\Lambda) = \bigl\{ e^{i\theta}(t + i\lambda) : t \in \mathbb{R},\ \lambda \in \Lambda \bigr\} \subseteq \mathbb{C}.
$$

Then $L_\theta(\Lambda)$ is a phase-retrieval uniqueness set for $\mathcal{F}$ if and only if $\Lambda$ is **not** contained in any arithmetic progression $a \mathbb{Z} + b$ with $a, b \in \mathbb{R}$ (note that the degenerate case $a = 0$ covers singletons $\{b\}$ and any two-point set $\{\lambda_1, \lambda_2\}$ lies in an arithmetic progression, so $\Lambda$ must contain at least three points).

In particular, three parallel lines with irrational spacing ratio $(\lambda_3 - \lambda_1) / (\lambda_2 - \lambda_1) \notin \mathbb{Q}$ suffice for holomorphic phase retrieval in $\mathcal{F}^2(\mathbb{C})$ and hence for Gaussian Gabor phase retrieval on $L^2(\mathbb{R})$, whereas infinitely many equally spaced parallel lines—and therefore every lattice—always fail.

## Depends on

- [Holomorphic phase retrieval in Bargmann–Fock space](holomorphic-phase-retrieval-on-bargmann-fock-space.md)
- [Non-uniqueness of single-window STFT phase retrieval on all lattices](gabor-phase-retrieval-non-uniqueness-on-lattices.md)

## Proof depends on

- [Holomorphic phase retrieval in Bargmann–Fock space](holomorphic-phase-retrieval-on-bargmann-fock-space.md)
- [Non-uniqueness of single-window STFT phase retrieval on all lattices](gabor-phase-retrieval-non-uniqueness-on-lattices.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Finiteness of modular orbits implies containment in a lattice](finiteness-of-modular-orbits-implies-lattice-containment.md)
- [Periodicity of exponents and zero-multiplicity differences from two parallel lines](periodicity-of-exponent-and-zero-multiplicity-on-parallel-lines.md)
- [Non-uniqueness of holomorphic phase retrieval on arithmetic progressions of parallel lines](non-uniqueness-of-holomorphic-phase-retrieval-on-arithmetic-progressions.md)
- [Identity theorem for a sequence of zeros](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-a-sequence-of-zeros.md)
- [Weierstrass theorem on prescribed simple zeros](../../complex-analysis/entire-functions/weierstrass-factorization.md)

## Expansion

- Prove that every nonzero entire function $F \colon \mathbb{C} \to \mathbb{C}$ with a zero of order $m$ at $0$ factors as $F(z) = z^m e^{f(z)} P(z)$ where $f$ is entire and $P$ is a Weierstrass product of elementary factors over the remaining zeros of $F$ (used without proof in Liehr 2024, Section 3, proof of Theorem 1.1).

## Sources

- L. Liehr, *Arithmetic progressions and holomorphic phase retrieval*, Bull. London Math. Soc. 56 (2024), 3316–3330, Theorem 1.1 and §3, [doi:10.1112/blms.13134](https://doi.org/10.1112/blms.13134).
- P. Grohs and L. Liehr, *Injectivity of Gabor phase retrieval from lattice measurements*, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, [doi:10.1016/j.acha.2022.09.001](https://doi.org/10.1016/j.acha.2022.09.001).
