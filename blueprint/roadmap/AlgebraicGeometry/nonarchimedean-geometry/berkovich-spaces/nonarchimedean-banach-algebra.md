# Non-Archimedean Banach algebra

A non-Archimedean Banach algebra over a complete non-Archimedean valued field $(k, |\cdot|)$ is a commutative unital $k$-algebra $A$ equipped with a complete ultrametric norm satisfying $\|fg\| \le \|f\|\|g\|$ and compatibility with scalar multiplication.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field, meaning a field equipped with a multiplicative absolute value $|\cdot| : k \to \mathbb{R}_{\ge 0}$ obeying the ultrametric inequality $|a + b| \le \max(|a|, |b|)$ for all $a, b \in k$ (including the trivially valued case $|a| = 1$ for $a \neq 0$) that is complete for the metric $d(a, b) = |a - b|$.

A **non-Archimedean** $k$-**Banach algebra** is a commutative unital $k$-algebra $A$ together with a function $\|\cdot\| : A \to \mathbb{R}$ taking values in $\mathbb{R}_{\ge 0}$ such that for all $f, g \in A$ and $a \in k$:

1. $\|f\| = 0$ if and only if $f = 0$;
2. $\|f + g\| \le \max(\|f\|, \|g\|)$;
3. $\|fg\| \le \|f\| \|g\|$;
4. $\|1\| = 1$ whenever $A \neq 0$ (and $\|1\| = 0$ when $A = 0$, which follows since then $1 = 0$ and $\|0\| = 0$);
5. $\|af\| = |a| \|f\|$;
6. $A$ is complete with respect to the metric $d(f, g) = \|f - g\|$, i.e. every Cauchy sequence converges.

A $k$-algebra homomorphism $\varphi : A \to B$ between $k$-Banach algebras is **bounded** if there exists $C > 0$ such that $\|\varphi(f)\|_B \le C \|f\|_A$ for all $f \in A$, **contractive** if one may take $C = 1$, and **admissible** (when surjective) if the norm on $B$ is equivalent to the quotient norm induced from $A$ via $\varphi$, i.e. with the quotient norm $\|g\|_{\mathrm{quot}} = \inf\{\|f\|_A : \varphi(f) = g\}$ there exist $C_1, C_2 > 0$ with $\|g\|_B \le C_1 \|g\|_{\mathrm{quot}}$ and $\|g\|_{\mathrm{quot}} \le C_2 \|g\|_B$ for all $g \in B$.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.1, pp. 10–12.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Chapter 1, Sections 1.2–1.5, and Chapter 3, Section 3.1.
