# Non-uniqueness of holomorphic phase retrieval on arithmetic progressions of parallel lines

Let $\theta \in \mathbb{R}$, let $\Lambda \subseteq a\mathbb{Z} + b$ for some $a, b \in \mathbb{R}$, and let $\mathcal{F}$ be a complex vector space of entire functions on $\mathbb{C}$ containing every exponential function $z \mapsto e^{\xi z}$ with $\xi \in \mathbb{C} \setminus \{0\}$. Then $e^{i\theta}(\mathbb{R} + i\Lambda)$ is not a [phase-retrieval uniqueness set](holomorphic-phase-retrieval-on-bargmann-fock-space.md) for $\mathcal{F}$: replacing $a = 0$ by any $a \ne 0$ with $\Lambda \subseteq a\mathbb{Z} + b$, the functions in $\mathcal{F}$ given for $(c, c') = (1, i)$ by

$$
F(z) = c \exp\Bigl(\frac{\pi b}{a} i\Bigr) \exp\Bigl(-\frac{\pi e^{-i\theta}}{a} z\Bigr) + c' \exp\Bigl(-\frac{\pi b}{a} i\Bigr) \exp\Bigl(\frac{\pi e^{-i\theta}}{a} z\Bigr),
$$

$$
H(z) = \overline{c} \exp\Bigl(\frac{\pi b}{a} i\Bigr) \exp\Bigl(-\frac{\pi e^{-i\theta}}{a} z\Bigr) + \overline{c'} \exp\Bigl(-\frac{\pi b}{a} i\Bigr) \exp\Bigl(\frac{\pi e^{-i\theta}}{a} z\Bigr)
$$

satisfy $|F(z)| = |H(z)|$ for all $z \in e^{i\theta}(\mathbb{R} + i\Lambda)$, while there is no unimodular constant $\nu \in \mathbb{C}$ ($|\nu| = 1$) with $F = \nu H$.

## Depends on

- [Holomorphic phase retrieval in Bargmann–Fock space](holomorphic-phase-retrieval-on-bargmann-fock-space.md)

## Proof depends on

- Finite linear independence of distinct exponential functions on $\mathbb{C}$ (Lang, *Algebra*, Chapter VI, Theorem 4.1).

## Expansion

Prove finite linear independence of distinct exponential functions $z \mapsto e^{\xi z}$ on $\mathbb{C}$ (Lang, *Algebra*, Chapter VI, Theorem 4.1).

## Sources

- L. Liehr, *Arithmetic progressions and holomorphic phase retrieval*, Bull. London Math. Soc. 56 (2024), 3316–3330, Theorem 1.1, Step 1 (necessity), [doi:10.1112/blms.13134](https://doi.org/10.1112/blms.13134).
