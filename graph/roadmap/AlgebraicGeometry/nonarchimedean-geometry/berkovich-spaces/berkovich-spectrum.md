# Berkovich spectrum of a Banach algebra

The Berkovich spectrum $\mathcal{M}(A)$ of a non-Archimedean $k$-Banach algebra $A$ is the space of bounded multiplicative seminorms on $A$ extending the valuation on $k$, equipped with the weakest evaluation topology.

Let $(A, \|\cdot\|)$ be a nonzero non-Archimedean $k$-Banach algebra over a complete non-Archimedean field $(k, |\cdot|)$. The **Berkovich spectrum** (or **Gel'fand spectrum**) $\mathcal{M}(A)$ is the set of all maps $|\cdot|_x : A \to \mathbb{R}_{\ge 0}$ satisfying:

1. $|0|_x = 0$ and $|1|_x = 1$;
2. $|f + g|_x \le \max(|f|_x, |g|_x)$ and $|fg|_x = |f|_x |g|_x$ for all $f, g \in A$;
3. $|a|_x = |a|$ for all $a \in k$;
4. $|f|_x \le \|f\|$ for all $f \in A$.

The space $\mathcal{M}(A)$ is given the weakest topology making the evaluation map $x \mapsto |f|_x \in \mathbb{R}_{\ge 0}$ continuous for every $f \in A$. Every point $x \in \mathcal{M}(A)$ determines a prime ideal $\mathfrak{p}_x = \{f \in A : |f|_x = 0\}$ (called the **kernel** or **support** of $x$), a multiplicative absolute value on the fraction field $\operatorname{Frac}(A / \mathfrak{p}_x)$, and its completion $\mathcal{H}(x)$, the **completed residue field** at $x$, together with a bounded evaluation character $\chi_x : A \to \mathcal{H}(x)$.

A bounded homomorphism $\varphi : A \to B$ with $\|\varphi\| \le 1$ induces a continuous map $\mathcal{M}(\varphi) : \mathcal{M}(B) \to \mathcal{M}(A)$ via $|f|_{\mathcal{M}(\varphi)(y)} = |\varphi(f)|_y$.

## Depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.2 (definition preceding Theorem 1.2.1), pp. 12–14.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 2.1, pp. 7–10.
