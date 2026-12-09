# Spectral seminorm and uniform Banach algebra

The spectral seminorm of an element $f$ in a non-Archimedean $k$-Banach algebra $A$ is $\rho(f) = \lim_{n \to \infty} \|f^n\|^{1/n}$, which is the largest power-multiplicative seminorm bounded by $\|\cdot\|$.

Let $(A, \|\cdot\|)$ be a non-Archimedean $k$-Banach algebra over a complete non-Archimedean field $(k, |\cdot|)$. For each $f \in A$, submultiplicativity of $\|\cdot\|$ ensures that the sequence $\{\|f^n\|\}_{n \ge 1}$ is submultiplicative, so Fekete's lemma guarantees existence of the limit

$$\rho(f) = \lim_{n \to \infty} \|f^n\|^{1/n} = \inf_{n \ge 1} \|f^n\|^{1/n} \in [0, \|f\|].$$

The function $\rho : A \to \mathbb{R}_{\ge 0}$ is a **power-multiplicative** non-Archimedean $k$-algebra seminorm: for all $f, g \in A$, $a \in k$, and $m \ge 1$,

$$\rho(f + g) \le \max(\rho(f), \rho(g)), \quad \rho(fg) \le \rho(f)\rho(g), \quad \rho(f^m) = \rho(f)^m, \quad \rho(af) = |a|\rho(f).$$

An element $f \in A$ is **power-bounded** if $\sup_{n \ge 0} \|f^n\| < \infty$ (implying $\rho(f) \le 1$) and **topologically nilpotent** if $\lim_{n \to \infty} \|f^n\| = 0$ (equivalently $\rho(f) < 1$). The algebra $A$ is **uniform** if $\rho$ is a norm equivalent to $\|\cdot\|$ on $A$; in particular, every uniform $k$-Banach algebra is reduced.

## Depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.3, pp. 17–19.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 1.3.2 (Proposition 1) and Section 6.2.1.
