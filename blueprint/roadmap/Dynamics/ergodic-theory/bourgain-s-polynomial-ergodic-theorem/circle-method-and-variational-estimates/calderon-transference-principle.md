# Calderón transference principle for ergodic maximal and variational bounds

Calderón's transference principle reduces $L^p$ maximal and variational inequalities for polynomial ergodic averages on any invertible measure-preserving system to the corresponding discrete operators on $\ell^p(\mathbb{Z})$.

Let $(X, \mathcal{B}, \mu)$ be a $\sigma$-finite measure space, let $T : X \to X$ be an invertible measure-preserving transformation, let $1 \le p < \infty$, and let $a : \mathbb{N} \to \mathbb{Z}$ be a sequence of integers. For each finite $N \ge 1$, define the ergodic averages $A_N f(x) = \frac{1}{N} \sum_{k=0}^{N-1} f(T^{a(k)} x)$ on $X$ and the discrete shift averages $\widetilde{A}_N g(m) = \frac{1}{N} \sum_{k=0}^{N-1} g(m + a(k))$ on $\mathbb{Z}$.

Suppose there exists a constant $C > 0$ such that for every finite index set $I \subset \mathbb{N}_{\ge 1}$ and every $g \in \ell^p(\mathbb{Z})$, the discrete maximal inequality holds:

$$\left\| \sup_{N \in I} |\widetilde{A}_N g| \right\|_{\ell^p(\mathbb{Z})} \le C \|g\|_{\ell^p(\mathbb{Z})}.$$

Then the same bound transfers with the identical constant $C$ to $(X, \mu, T)$: for every $f \in L^p(X, \mu)$,

$$\left\| \sup_{N \ge 1} |A_N f| \right\|_{L^p(X, \mu)} \le C \|f\|_{L^p(X, \mu)}.$$

For polynomial sequences $a$, Mirek–Stein–Trojan (2017, §1, after Theorem C) deduce $r$-variational bounds for $(A_N f)_{N \ge 1}$ from the corresponding discrete inequalities by Calderón's transference principle; Jones–Seeger–Wright (2008, §1, p. 3) state this for strong $q$-variations of the ordinary averages $\frac{1}{N} \sum_{n=1}^{N} f(T^n x)$. The proof evaluates the discrete inequality on truncated orbit functions $g_x(m) = f(T^m x) \mathbf{1}_{[-L, L]}(m)$, integrates over $x \in X$ using measure preservation of $T$, and lets $L \to \infty$.

## Depends on

- [$r$-variation seminorm and $\lambda$-jump counting function](r-variation-and-lambda-jump-seminorms.md)
- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Proof depends on

- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Sources

- A. P. Calderón, *Ergodic theory and translation-invariant operators*, Proc. Natl. Acad. Sci. USA 59(2) (1968), 349–353, [DOI: 10.1073/pnas.59.2.349](https://doi.org/10.1073/pnas.59.2.349).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §1, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
- R. L. Jones, A. Seeger, and J. Wright, *Strong variational and jump inequalities in harmonic analysis*, Trans. Amer. Math. Soc. 360(12) (2008), 6711–6742, §1, p. 3, [DOI: 10.1090/s0002-9947-08-04538-8](https://doi.org/10.1090/s0002-9947-08-04538-8).
- M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators of Radon type: Variational estimates*, Invent. Math. 209(3) (2017), 665–748, §1, after Theorem C, [DOI: 10.1007/s00222-017-0718-4](https://doi.org/10.1007/s00222-017-0718-4).
